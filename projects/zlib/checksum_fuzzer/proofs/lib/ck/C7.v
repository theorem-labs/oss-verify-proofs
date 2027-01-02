(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/CkA/: CrcA_zloop8.v (release lines 20-21,
   37-40, 42-44, 46-59, 115-119, 121-125, 127-172, 174-201, 203-218; addresses written as Symbols names), CrcA_z.v
   (release lines 17-27, 29-43, 45-54, 56-63), FuzzA_a.v (release lines 19-25, 27-28, 30-45, 65-68, 70-73, 75-82, 84-89,
   91-96, 98-111), FuzzA_b.v (release lines 38, 40-43, 49-91, 93-132), FuzzA_c.v (release lines 19-28, 55, 57-62,
   68-146), FuzzA_d.v (release lines 44-51, 57-120, 122-170, 173-203, 205-220; addresses written as Symbols names),
   CkA_closed.v (release lines 8-11); projects/zlib/checksum_fuzzer/proofs/lib/ck/: PTsafeMain.v, sha256
   50cb17056c4d8be524415d95f24f555926664b3a5ab0279945e6004e33ea8dd0 (not in the release; that file was made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: ATsafeMain.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; this module has, more than PTsafeMain.v, 6 Local redefinitions that set
   the tactic hooks addr_diff, transport_after_call, zs_idioms, zs_idioms_in, zs_wrap and zs_wrap_in back to their
   release bodies, copied (renamed with _default) in the Defaults_ modules of ck/C7_1.v; 1 other Local redefinition, of
   transport_chunks, with the body that a release file gives it, but with names in it written with a longer module path
   in front (for example store_ctx as
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx); Local Unset Keyed
   Unification (1 line); this module has 4 Require or Import sentences in place of 2 of PTsafeMain.v's), AsanModelOK.v,
   sha256 4b6696a5e3473747a68e0907dbfcfee11307f9e61bb233d7e8ecda490b9a97fd (not in the release; that file was made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: AMain_closed.v (lines 66-72) at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; this module has, more than AsanModelOK.v, 2 Local redefinitions that set
   the tactic hooks addr_diff and transport_after_call back to their release bodies, copied (renamed with _default) in
   the Defaults_ modules of ck/C7_1.v; 1 other Local redefinition, of transport_chunks, with the body that a release
   file gives it, but with names in it written with a longer module path in front (for example store_ctx as
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx); Local Unset Keyed
   Unification (1 line); this module has 3 Require or Import sentences in place of 1 of AsanModelOK.v's); the Requires
   of CkAShadow, CkATables, PTCostItems, PTsafeAlloc, PTsafeOps and PTsafeProg removed, as other Requires of this file
   already load them (the Imports of CkAShadow, CkATables, PTCostItems, PTsafeAlloc, PTsafeOps and PTsafeProg kept); in
   the 7 modules made from release files, these sentences that the release texts do not have: 21 Local redefinitions of
   lia, lia3 and tlia that first run the hypothesis selection of ZArithSel (a Require of ZArithSel in all 7 modules); 42
   Local redefinitions that set the tactic hooks addr_diff, transport_after_call, zs_idioms, zs_idioms_in, zs_wrap and
   zs_wrap_in back to their release bodies, copied (renamed with _default) in the Defaults_ modules of ck/C7_1.v; 21
   other Local redefinitions, of transport_chunks, zify_convert_to_euclidean_division_equations_flag and zify_pre_extra,
   each with the body that a release file gives that tactic (7 of them with names in the body written with a longer
   module path in front, for example store_ctx as
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx); Local Unset Keyed
   Unification in 7 modules; Proof using lines on 4 lemmas, each followed by ltac2:(PinC.pin_clear [...]), which clears
   from the proof's context the section variables that its list does not name, but not one that the goal depends on, nor
   a section Let whose hypotheses all stay; in those modules, besides the Requires of ZArithSel, 47 Require, Import and
   Export sentences that the release texts do not have (18 Import sentences of modules of the merged ck/ files (for
   example Import C7_3.CkATables); 13 release sentences with some of their names only; 1 Require of lib/Symbols.v; 11
   Imports by full module path (for example Import
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.CkA.CkATables); 4 others (for example From
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Cells Image)), in place of
   7 of theirs; in the 7 modules made from release files, against the release texts, leaving out changes only of white
   space or of these kinds (Require, Import and Export sentences; numbers written as Symbols names; Proof using lines;
   pin_clear steps; Local redefinitions of tactics; and Local Set and Unset Keyed Unification lines): 2 new or changed
   proofs, in the module CrcA_z; besides the cited lines, the modules with cited lines copy word for word these lines of
   the same release files (each release line counted once): 52 lines of Require and Import sentences; 102 lines of
   Section, Variables, Hypothesis and End sentences; 8 lines of Unset sentences; 7 lines of Open Scope sentences; and 64
   lines of Ltac definitions and Ltac redefinitions; outside the cited lines, the modules with cited lines hold 1
   release line whose only change is white space (line breaks or indentation), and 4 whose only change, apart from white
   space, is that numbers are written as Symbols names. *)
(* Modified by Theorem Labs, 2026-12: 25 Local redefinitions of tactics from Stdlib's Zify and PreOmega
   and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v, Lib/ZifyLit.v and LibA/StepF.v,
   so its proofs run the same tactic bodies as before; 1 of them is in the module PTsafeMain; 6 of them
   are in the modules made from release files (the release texts do not have them). *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   1 comment is removed. *)
Set Warnings "-require-in-module".
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require C7_13.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac StepF.step_core segs RNG R F pc fc rv m ro ::= StepF.step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepF.zstep ::= StepF.zstep_of_stepf.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.

Module CrcA_zloop8.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Arr Bytes
  MachineStepsAndNumberGoals.
Import Arr Bytes MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require Import CkTables CkModel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.CkA Require
  AsanChecksumImageAndStatements.
Import AsanChecksumImageAndStatements.CkAImg.
Import AsanChecksumImageAndStatements.CkATables.
Import C7_3.CkATables.
Import AsanChecksumImageAndStatements.CkAShadow.
Import C7_3.CkAShadow.
Import AsanChecksumImageAndStatements.CkAIface.
Import C78.CrcATac C7_13.CkAKit C78.CrcAGlue C7_13.CrcA_zkit C7_13.CrcA_ztail.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
Import ListNotations.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac acc_hint ::= crcz_acc_hint.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Unset Keyed Unification.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C7_1.Defaults_Step.addr_diff_default E A.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C7_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.ZifyLit.zify_pre_extra ::= idtac.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C7_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C7_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Lemma crc_fold : forall c b ix, ix = Z.land (Z.lxor b c) 255 -> Z.lxor (c ≫ 8) (ctab ix) = crc_byte c b.
Proof. intros c b ix ->. reflexivity. Qed.
Section P.
  Variables (RNG : footprint)
            (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : amem) (lo A : Z) (bs : list Z).
  Hypothesis LOS : lo <= bv_unsigned sp - 144.
  Hypothesis KLO : KHIGH <= lo.
  Hypothesis CKSH : ck_sh m.
  Hypothesis BUF : ck_buf RNG m A bs.
  Hypothesis A1 : 1 <= A.
  Hypothesis ALO : A + Z.of_nat (length bs) <= lo.
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RISH : rng_aimg_sh RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Notation SP := (bv_unsigned sp).
  Notation LEN := (Z.of_nat (length bs)).
  Notation INV m1 := (crcz_inv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 SP lo A bs m m1).
  Notation POST res := (ck_postA 144 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc res lo m).
  Definition crc8 (c i : Z) : Z :=
    crc_byte (crc_byte (crc_byte (crc_byte (crc_byte (crc_byte (crc_byte (crc_byte c (bz bs i)) (bz bs (i + 1))) (bz bs (i + 2)))
      (bz bs (i + 3))) (bz bs (i + 4))) (bz bs (i + 5))) (bz bs (i + 6))) (bz bs (i + 7)).
  Lemma crc8_skipn : forall c i, 0 <= i -> i + 8 <= LEN ->
    crc_bytes c (skipn (Z.to_nat i) bs) = crc_bytes (crc8 c i) (skipn (Z.to_nat (i + 8)) bs).
  Proof using bs. ltac2:(PinC.pin_clear [@bs; @lo; @m; @CKSH; @KLO; @A]).
    intros c i Hi Hl. unfold crc8.
    rewrite (bz_skipn bs i), crc_bytes_cons by lia.
    rewrite (bz_skipn bs (i + 1)), crc_bytes_cons by lia. replace (i + 1 + 1) with (i + 2) by lia.
    rewrite (bz_skipn bs (i + 2)), crc_bytes_cons by lia. replace (i + 2 + 1) with (i + 3) by lia.
    rewrite (bz_skipn bs (i + 3)), crc_bytes_cons by lia. replace (i + 3 + 1) with (i + 4) by lia.
    rewrite (bz_skipn bs (i + 4)), crc_bytes_cons by lia. replace (i + 4 + 1) with (i + 5) by lia.
    rewrite (bz_skipn bs (i + 5)), crc_bytes_cons by lia. replace (i + 5 + 1) with (i + 6) by lia.
    rewrite (bz_skipn bs (i + 6)), crc_bytes_cons by lia. replace (i + 6 + 1) with (i + 7) by lia.
    rewrite (bz_skipn bs (i + 7)), crc_bytes_cons by lia. replace (i + 7 + 1) with (i + 8) by lia.
    reflexivity.
  Qed.
  Ltac tab_site r MU WA MI :=
    let w := getreg r in
    lazymatch w with
    | Z_to_bv 64 (Symbols.Asan.s_crc_table + Z.lxor ?bexp (Z.land ?cexp 255) ≪ 2) =>
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m1 _) =>
        let idx := fresh "idx" in let Hidx := fresh "Hidx" in let CR := fresh "CR" in
        set (idx := Z.land (Z.lxor bexp cexp) 255);
        pose proof (land255_range (Z.lxor bexp cexp)) as Hidx; fold idx in Hidx;
        pose proof (ctab_range idx) as CR;
        setreg r (Z_to_bv 64 (Symbols.Asan.s_crc_table + 4 * idx))
          ltac:(f_equal; subst idx; rewrite <- crc_idx_form by lia; rewrite Z.shiftl_mul_pow2 by lia; change (2^2) with 4; lia);
        let b2 := fresh "b" in let RD2 := fresh "RD" in let CK2 := fresh "CK" in let SR2 := fresh "SR" in let RDT := fresh "RDT" in
        destruct (tab_check_mu _ lo m m1 Symbols.Asan.s_crc_table 256 idx (ctab_unpoisoned m CKSH) MU WA
                    ltac:(lia) KLO ltac:(reflexivity) Hidx) as (b2 & RD2 & CK2 & SR2);
        pose proof (ctab_read m1 idx (Z_to_bv 64 (Symbols.Asan.s_crc_table + 4 * idx)) MI Hidx eq_refl) as RDT
      end
    | _ => fail "tab_site: register" r "holds" w
    end.
  Ltac fold_crc :=
    lazymatch goal with
    | |- context [Z.lxor (?c ≫ 8) (ctab ?ix)] =>
        let body := eval unfold ix in ix in
        lazymatch body with
        | Z.land (Z.lxor ?b c) 255 =>
            rewrite (crc_fold c b ix eq_refl);
            let R := fresh "CBR" in assert (R : 0 <= crc_byte c b < 2^32) by (apply crc_byte_range; lia)
        end
    end.
  Ltac byte_site a T OK UNP MU WA :=
    let b := fresh "b" in let RD := fresh "RD" in let CK := fresh "CK" in let SR := fresh "SR" in
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m1 _) =>
      destruct (unpoisoned_check_mu _ lo m m1 A (A + LEN) a 1 UNP MU WA
                  ltac:(lia) KLO ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)) as (b & RD & CK & SR)
    end;
    zstep; zstep; zstep; zstep; rewrite sxb_sval;
    zstep; rewrite zx32_lit by lia;
    zstep; ck_fast T OK CK; clear RD CK SR.
  Ltac tab_ck T OK :=
    zstep; zstep; zstep; rewrite sxb_sval; zstep;
    lazymatch goal with CK : sval _ = 0 \/ _ |- _ => ck_fast T OK CK; clear CK end.
  Ltac byte_blk i k :=
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m1 _) =>
      lazymatch goal with BY : bytes_at asegs m1 A (zb bs), BF : Forall _ bs |- _ =>
        let RDB := fresh "RDB" in
        pose proof (ck_buf_read m1 A bs (i + k) (Z_to_bv 64 (A + i + k)) BY ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RDB;
        zstep; cbv beta; rewrite (bz_val bs (i + k) BF)
      end
    end;
    zstep; zstep; fold_crc; zstep; zstep; zstep; zstep.
  Notation L8 pc x1 x7 x8 x9 x10 x13 x14 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 m1 t0v a1v a2v a7v cv :=
    (MS (mkR x1 (Z_to_bv 64 (SP + -144)) gp tp (Z_to_bv 64 t0v) (Z_to_bv 64 7) x7 x8 x9
             x10 (Z_to_bv 64 a1v) (Z_to_bv 64 a2v) x13 x14
             (Z_to_bv 64 2147450880) (Z_to_bv 64 Symbols.Asan.s_crc_table) (Z_to_bv 64 a7v) x18 x19 x20 x21 x22 x23 x24
               x25 x26 x27 x28 x29 x30 (Z_to_bv 64 cv))
        F (Z_to_bv 64 pc) fc None m1 (seg_rom asegs)).
  Definition loop8_post (m1 : amem) (i0 j c : Z)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x30 : word) : machine_state -> Prop :=
    fun ms' => exists (x7 x10 x13 x14 x28 x29 : word),
      ms' = L8 0x81648 x1 x7 x8 x9 x10 x13 x14 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 m1
               (2147450880 + Z.shiftr (A + i0) 3 + (j + 1)) (A + i0) (LEN - (i0 + 8 * (j + 1))) (8 * (j + 1)) (crc8 c (i0 + 8 * j)).
  Lemma crcz_loop8_body : forall (m1 : amem) (i0 j c : Z)
      (x1 x7 x8 x9 x10 x13 x14 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : word),
    INV m1 -> 0 <= i0 -> 0 <= j -> i0 + 8 * j + 8 <= LEN -> 0 <= c < 2^32 ->
    evtF asegs RNG (loop8_post m1 i0 j c x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x30)
      (L8 0x81424 x1 x7 x8 x9 x10 x13 x14 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 m1
          (2147450880 + Z.shiftr (A + i0) 3 + j) (A + i0) (LEN - (i0 + 8 * j)) (8 * j) c).
  Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF A1 ALO RI RISH.
    ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F;
    @fc; @m; @lo; @A; @bs; @LOS; @KLO; @CKSH; @BUF; @A1; @ALO; @RI; @RISH]).
    intros m1 i0 j c x1 x7 x8 x9 x10 x13 x14 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 HINV Hi0 Hj Hk Hc.
    pose proof HINV as (FRc & ST & MU & WM & MI & BY).
    pose proof BUF as (BY0 & BF & UNP & RB & RSH).
    pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (WA : wabove [(SP - 144, SP)] lo) by (cbn; lia).
    pose proof (ctab_shrng RNG RISH) as RSHT. unfold ACRCTAB in RSHT.
    unfold loop8_post, crc8. set (i := i0 + 8 * j) in *.
    pose proof (bz_range bs i BF) as BR0. pose proof (bz_range bs (i + 1) BF) as BR1.
    pose proof (bz_range bs (i + 2) BF) as BR2. pose proof (bz_range bs (i + 3) BF) as BR3.
    pose proof (bz_range bs (i + 4) BF) as BR4. pose proof (bz_range bs (i + 5) BF) as BR5.
    pose proof (bz_range bs (i + 6) BF) as BR6. pose proof (bz_range bs (i + 7) BF) as BR7.
    destruct (unpoisoned_check_mu _ lo m m1 A (A + LEN) (A + i) 1 UNP MU WA
                ltac:(lia) KLO ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)) as (b0 & RD0 & CK0 & SR0).
    replace (Z.shiftr (A + i) 3 + 2147450880) with (2147450880 + Z.shiftr (A + i0) 3 + j) in RD0
      by (subst i; replace (A + (i0 + 8 * j)) with (A + i0 + 8 * j) by lia; rewrite shiftr3_off by lia; lia).
    zstep. rewrite sxb_sval. zstep.
    setreg 10 (Z_to_bv 64 (A + i)) ltac:(f_equal; subst i; lia).
    zstep. ck_fast 14 0x81430 CK0. clear RD0 CK0 SR0.
    pose proof (ck_buf_read m1 A bs i (Z_to_bv 64 (A + i)) BY ltac:(lia) eq_refl) as RDB0.
    zstep. cbv beta. rewrite (bz_val bs i BF).
    zstep. zstep. zstep. zstep.
    tab_site 13 MU WA MI.
    tab_ck 7 0x81454.
    byte_site (A + i + 1) 28 0x8146c UNP MU WA.
    byte_blk i 1. tab_site 13 MU WA MI. tab_ck 28 0x81498. byte_site (A + i + 2) 29 0x814b0 UNP MU WA.
    byte_blk i 2. tab_site 13 MU WA MI. tab_ck 28 0x814dc. byte_site (A + i + 3) 29 0x814f4 UNP MU WA.
    byte_blk i 3. tab_site 13 MU WA MI. tab_ck 28 0x81520. byte_site (A + i + 4) 29 0x81538 UNP MU WA.
    byte_blk i 4. tab_site 13 MU WA MI. tab_ck 28 0x81564. byte_site (A + i + 5) 29 0x8157c UNP MU WA.
    byte_blk i 5. tab_site 13 MU WA MI. tab_ck 28 0x815a8. byte_site (A + i + 6) 29 0x815c0 UNP MU WA.
    byte_blk i 6. tab_site 13 MU WA MI. tab_ck 28 0x815ec. byte_site (A + i + 7) 29 0x81604 UNP MU WA.
    byte_blk i 7. tab_site 10 MU WA MI. tab_ck 7 0x81630.
    zstep. rewrite zx32_lit by lia.
    zstep. zstep. zstep. zstep. fold_crc. zstep.
    setreg 5 (Z_to_bv 64 (2147450880 + Z.shiftr (A + i0) 3 + (j + 1))) ltac:(f_equal; lia).
    setreg 12 (Z_to_bv 64 (LEN - (i0 + 8 * (j + 1)))) ltac:(f_equal; subst i; lia).
    setreg 17 (Z_to_bv 64 (8 * (j + 1))) ltac:(f_equal; lia).
    apply evtF_done. do 6 eexists. reflexivity.
  Qed.
  Lemma crcz_loop8 : forall (k : nat) (m1 : amem) (i0 j c res : Z)
      (x1 x7 x8 x9 x10 x13 x14 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : word),
    INV m1 -> 0 <= i0 -> 0 <= j -> 8 * Z.of_nat (S k) <= LEN - (i0 + 8 * j) < 8 * Z.of_nat (S k) + 8 -> 0 <= c < 2^32 ->
    res = Z.lxor (crc_bytes c (skipn (Z.to_nat (i0 + 8 * j)) bs)) M32 ->
    evtF asegs RNG (POST res)
      (L8 0x81424 x1 x7 x8 x9 x10 x13 x14 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 m1
          (2147450880 + Z.shiftr (A + i0) 3 + j) (A + i0) (LEN - (i0 + 8 * j)) (8 * j) c).
  Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF A1 ALO RI RISH RSTK.
    ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F;
    @fc; @m; @lo; @A; @bs; @LOS; @KLO; @CKSH; @BUF; @A1; @ALO; @RI; @RISH; @RSTK]).
    induction k as [|k IH];
      intros m1 i0 j c res x1 x7 x8 x9 x10 x13 x14 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 HINV Hi0 Hj Hk Hc HR;
      pose proof KLO as KLO'; unfold KHIGH in KLO'; pose_sp_range sp;
      pose proof HINV as (FRc & ST & MU & WM & MI & BY);
      assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption);
      rewrite (crc8_skipn c (i0 + 8 * j)) in HR by lia;
      assert (C8R : 0 <= crc8 c (i0 + 8 * j) < 2^32) by (unfold crc8; repeat apply crc_byte_range; exact Hc);
      (eapply evtF_cut; [eapply (crcz_loop8_body m1 i0 j c); first [exact HINV | lia]|]);
      cbv beta; intros ms' (y7 & y10 & y13 & y14 & y28 & y29 & ->);
      zstep; if_cases K; zify_cond K.
    - exfalso. lia.
    -
      zstep. zstep.
      setreg 11 (Z_to_bv 64 (A + (i0 + 8 * (j + 1)))) ltac:(f_equal; lia).
      eapply crcz_bytes with (i := i0 + 8 * (j + 1)) (c := crc8 c (i0 + 8 * j)); try eassumption; try lia.
      rewrite HR. replace (i0 + 8 * j + 8) with (i0 + 8 * (j + 1)) by lia. reflexivity.
    - eapply (IH m1 i0 (j + 1) (crc8 c (i0 + 8 * j))); [exact HINV| lia | lia | lia | exact C8R|].
      rewrite HR. replace (i0 + 8 * j + 8) with (i0 + 8 * (j + 1)) by lia. reflexivity.
    - exfalso. lia.
  Qed.
  Lemma crcz_tail : crcz_tail_stmt RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs.
  Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF A1 ALO RI RISH RSTK.
    ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F;
    @fc; @m; @lo; @A; @bs; @LOS; @KLO; @CKSH; @BUF; @A1; @ALO; @RI; @RISH; @RSTK]).
    unfold crcz_tail_stmt.
    intros m1 i c res x1 x5 x6 x7 x8 x9 x10 x13 x14 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 HINV Hi Hc HR.
    pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
    pose proof HINV as (FRc & ST & MU & WM & MI & BY).
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    zstep. zstep. if_cases K; zify_cond K.
    - eapply crcz_bytes with (i := i) (c := c); try eassumption.
    - zstep. zstep. zstep. zstep.
      setreg 5 (Z_to_bv 64 (2147450880 + Z.shiftr (A + i) 3 + 0)) ltac:(f_equal; lia).
      setreg 12 (Z_to_bv 64 (LEN - (i + 8 * 0))) ltac:(f_equal; lia).
      setreg 17 (Z_to_bv 64 (8 * 0)) ltac:(reflexivity).
      eapply (crcz_loop8 (Z.to_nat ((LEN - i) / 8 - 1)) m1 i 0 c); try eassumption; try lia.
      rewrite HR. replace (i + 8 * 0) with i by lia. reflexivity.
  Qed.
End P.
End CrcA_zloop8.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Module CrcA_z.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Arr Bytes.
Import Arr Bytes MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require Import CkTables CkModel CkMathCrc CkWalk.
Import AsanChecksumImageAndStatements.CkAImg.
Import AsanChecksumImageAndStatements.CkATables.
Import C7_3.CkATables.
Import AsanChecksumImageAndStatements.CkAShadow.
Import C7_3.CkAShadow.
Import AsanChecksumImageAndStatements.CkAIface.
Import C78.CrcATac C7_13.CkAKit C78.CrcAGlue C78.CrcAMirror C7_3.CrcAMirror C7_13.CrcA_zkit C7_13.CrcA_zkit2
  C7_13.CrcA_ztail C7.CrcA_zloop8 C7_13.CrcA_zlast C7_13.CrcA_zentry.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
Import ListNotations.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Unset Keyed Unification.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C7_1.Defaults_Step.addr_diff_default E A.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C7_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.ZifyLit.zify_pre_extra ::= idtac.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C7_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C7_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Theorem crc32_z_proofA : crc32_z_stmtA.
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         Fr fc m lo c A bs MI ST LOS KLO GOT SHB CKSH E0 Hc E1 A1 ALO E2 BUF RI RISH RSTK.
  subst a0 a1 a2. unfold CK_CRC32Z_STACK in *. unfold ACK_CRC32Z.
  assert (TAIL : crcz_tail_stmt RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 Fr fc m lo A bs)
    by (eapply crcz_tail; eassumption).
  assert (LAST : crcz_last_stmt RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 Fr fc m lo A bs)
    by (unfold crcz_last_stmt; intros; eapply crcz_last; eassumption).
  eapply crcz_main; eassumption.
Qed.
Theorem crc32_z_null_proofA : crc32_z_null_stmtA.
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         Fr fc m lo MI ST LOS KLO E1 RSTK.
  subst a1. unfold CK_CRC32Z_STACK in *. unfold ACK_CRC32Z.
  pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  pose proof (munch_refl [(bv_unsigned sp - 144, bv_unsigned sp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  carve_frame 144%nat ST.
  do 14 zstep.
  zstep. if_cases K0; zify_cond K0. 2:{ exfalso. apply K0. reflexivity. }
  zstep. zstep.
  do 15 zstep.
  release_frame FR ST (bv_unsigned sp). finish.
Qed.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Cells Image.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require Import CodeAt.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require P7.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Link Require Rec_Asan.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols.
(** From the walk of zshared/P7.v, with crc32's code in the ASan build (a jump to crc32_z) checked by computation *)
Theorem crc32_proofA : crc32_stmtA.
Proof.
  assert (C : code_ok asegs Symbols.Asan.s_crc32 (P7.zext_jump_items Symbols.Asan.s_crc32_z))
    by (apply code_okb_sound; vm_compute; reflexivity).
  exact (P7.crc32_w asegs Rec_Asan.rec C crc32_z_proofA).
Qed.
Theorem crc32_null_proofA : crc32_null_stmtA.
Proof.
  assert (C : code_ok asegs Symbols.Asan.s_crc32 (P7.zext_jump_items Symbols.Asan.s_crc32_z))
    by (apply code_okb_sound; vm_compute; reflexivity).
  exact (P7.crc32_null_w asegs Rec_Asan.rec C crc32_z_null_proofA).
Qed.
End CrcA_z.
Module FuzzA_a.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Arr Bytes.
Import Arr Bytes MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require Import CkTables CkModel CkMathCrc CkMathAdler CkWalk CkHarness.
Import AsanChecksumImageAndStatements.CkAImg.
Import AsanChecksumImageAndStatements.CkATables.
Import C7_3.CkATables.
Import AsanChecksumImageAndStatements.CkAShadow.
Import C7_3.CkAShadow.
Import AsanChecksumImageAndStatements.CkAIface.
Import C78.CrcATac C7_13.CkAKit C78.FuzzAGlue C7_13.AdlA_closed.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac acc_hint ::= acc_hint_shrng.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Unset Keyed Unification.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C7_1.Defaults_Step.addr_diff_default E A.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C7_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.ZifyLit.zify_pre_extra ::= idtac.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C7_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C7_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Definition fz_FRAME (sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m1 : amem) : Prop := exists junk,
  rw_cells asegs m1 (bv_unsigned sp + -112)
    [CB 8 junk; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Definition fz_INV (sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m : amem) (lo D : Z) (bs : list Z) (m1 : amem) : Prop :=
  fz_FRAME sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 /\ stk asegs m1 lo (bv_unsigned sp + -112)
  /\ munch [(bv_unsigned sp - 272, bv_unsigned sp)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1
  /\ bytes_at asegs m1 D (zb bs) /\ rt_got m1 /\ rt_shbase m1.
Lemma fz_W_above : forall sp : word, wabove [(bv_unsigned sp - 272, bv_unsigned sp)] (bv_unsigned sp - 272).
Proof. intros sp. cbn. split; [lia| exact I]. Qed.
Lemma CRC32Z_u : crc32_z_stmtA -> ltac:(let T := eval unfold crc32_z_stmtA, CK_CRC32Z_STACK in crc32_z_stmtA in exact T).
Proof. exact (fun H => H). Qed.
Lemma CRC32_u : crc32_stmtA -> ltac:(let T := eval unfold crc32_stmtA, CK_CRC32Z_STACK in crc32_stmtA in exact T).
Proof. exact (fun H => H). Qed.
Lemma CRC32N_u : crc32_null_stmtA -> ltac:(let T := eval unfold crc32_null_stmtA, CK_CRC32Z_STACK in crc32_null_stmtA in exact T).
Proof. exact (fun H => H). Qed.
Lemma COMB_u : crc32_combine_stmtA -> ltac:(let T := eval unfold crc32_combine_stmtA, CK_COMBINE_STACK in crc32_combine_stmtA in exact T).
Proof. exact (fun H => H). Qed.
Lemma GEN_u : crc32_combine_gen_stmtA -> ltac:(let T := eval unfold crc32_combine_gen_stmtA, CK_GEN_STACK in crc32_combine_gen_stmtA in exact T).
Proof. exact (fun H => H). Qed.
Lemma ADLZ_u : ltac:(let T := eval unfold adler32_z_stmtA, CK_ADLER32Z_STACK in adler32_z_stmtA in exact T).
Proof. exact adler32_z_A. Qed.
Lemma ADL_u : ltac:(let T := eval unfold adler32_stmtA, CK_ADLER32Z_STACK in adler32_stmtA in exact T).
Proof. exact adler32_A. Qed.
Lemma ADLN_u : ltac:(let T := eval unfold adler32_null_stmtA, CK_ADLER32Z_STACK in adler32_null_stmtA in exact T).
Proof. exact adler32_null_A. Qed.
Section P.
  Variables (RNG : footprint)
            (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
            (FR : bvmap 5 word) (fc : bv 32) (m : amem) (lo : Z) (D n : Z) (bs : list Z).
  Hypothesis LOS : lo <= bv_unsigned sp - 272.
  Hypothesis KLO : KHIGH <= lo.
  Hypothesis D1 : 1 <= D.
  Hypothesis NL : Z.of_nat (length bs) = n.
  Hypothesis DLO : D + n <= lo.
  Hypothesis BF : Forall (fun b => 0 <= b < 256) bs.
  Hypothesis UNP : unpoisoned m D (D + n).
  Hypothesis RB : rng RNG D n.
  Hypothesis RS : shrng RNG D (D + n).
  Hypothesis CKSH : ck_sh m.
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RISH : rng_aimg_sh RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Notation SP := (bv_unsigned sp).
  Notation W := [(SP - 272, SP)].
  Notation POST res := (ck_postA 272 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc res lo m).
  Notation INV := (fz_INV sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m lo D bs).
  Lemma fz_cksh : forall m1, INV m1 -> ck_sh m1.
  Proof using All.
    intros m1 (_ & _ & MU & _). eapply (ck_sh_mu W (SP - 272)); [exact CKSH| exact MU| apply fz_W_above|]. unfold KHIGH in *. lia.
  Qed.
  Lemma fz_buf : forall m1 (off k : nat), INV m1 -> (off + k <= length bs)%nat ->
    ck_buf RNG m1 (D + Z.of_nat off) (firstn k (skipn off bs)).
  Proof using All.
    intros m1 off k (_ & _ & MU & _ & _ & BY & _) Hk.
    apply ck_buf_sub; [|exact Hk].
    split; [exact BY|]. split; [exact BF|]. rewrite NL. split; [|split; [exact RB| exact RS]].
    eapply (unpoisoned_mu W (SP - 272)); [exact UNP| exact MU| apply fz_W_above| lia| unfold KHIGH in *; lia].
  Qed.
  Lemma fz_bufZ : forall m1 off k, INV m1 -> 0 <= off -> 0 <= k -> off + k <= n ->
    ck_buf RNG m1 (D + off) (fz_chunk bs off k).
  Proof using All.
    intros m1 off k I1 H0 Hk H. unfold fz_chunk.
    replace (D + off) with (D + Z.of_nat (Z.to_nat off)) by lia. apply fz_buf; [exact I1| lia].
  Qed.
  Lemma fz_buf_whole : forall m1, INV m1 -> ck_buf RNG m1 D bs.
  Proof using All.
    intros m1 (_ & _ & MU & _ & _ & BY & _).
    split; [exact BY|]. split; [exact BF|]. rewrite NL. split; [|split; [exact RB| exact RS]].
    eapply (unpoisoned_mu W (SP - 272)); [exact UNP| exact MU| apply fz_W_above| lia| unfold KHIGH in *; lia].
  Qed.
  Lemma fz_epi : forall m1 (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    INV m1 ->
    evtF asegs RNG (POST 0)
      (MS (mkR x1 (Z_to_bv 64 (SP + -112)) gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 0x807c4) fc None m1 (seg_rom asegs)).
  Proof using All.
    intros m1 x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           ([junk FRM] & ST & MU & WM & MI & BY & GOT & SHB).
    pose proof KLO as KLO'. unfold KHIGH in KLO'.
    do 16 zstep.
    release_frame FRM ST (bv_unsigned sp).
    finish.
    all: try assumption.
  Qed.
End P.
End FuzzA_a.
Module FuzzA_b.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Arr Bytes.
Import Arr Bytes MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require Import CkTables CkModel CkMathCrc CkMathAdler CkWalk CkHarness.
Import AsanChecksumImageAndStatements.CkAImg.
Import AsanChecksumImageAndStatements.CkATables.
Import C7_3.CkATables.
Import AsanChecksumImageAndStatements.CkAShadow.
Import C7_3.CkAShadow.
Import AsanChecksumImageAndStatements.CkAIface.
Import C78.CrcATac C7_13.CkAKit C78.FuzzAGlue C7_13.AdlA_closed C7.FuzzA_a.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac acc_hint ::= acc_hint_shrng.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Unset Keyed Unification.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C7_1.Defaults_Step.addr_diff_default E A.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C7_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.ZifyLit.zify_pre_extra ::= idtac.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C7_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C7_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section P.
  Variables (RNG : footprint)
            (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
            (FR : bvmap 5 word) (fc : bv 32) (m : amem) (lo : Z) (D n : Z) (bs : list Z).
  Hypothesis LOS : lo <= bv_unsigned sp - 272.
  Hypothesis KLO : KHIGH <= lo.
  Hypothesis D1 : 1 <= D.
  Hypothesis NL : Z.of_nat (length bs) = n.
  Hypothesis DLO : D + n <= lo.
  Hypothesis BF : Forall (fun b => 0 <= b < 256) bs.
  Hypothesis UNP : unpoisoned m D (D + n).
  Hypothesis RB : rng RNG D n.
  Hypothesis RS : shrng RNG D (D + n).
  Hypothesis CKSH : ck_sh m.
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RISH : rng_aimg_sh RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Hypothesis NR : 1 <= n <= 2^20.
  Notation SP := (bv_unsigned sp).
  Notation POST res := (ck_postA 272 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc res lo m).
  Notation INV := (fz_INV sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m lo D bs).
  Notation CTXA L := (L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc m lo D n bs
                        LOS KLO D1 NL DLO BF UNP RB RS CKSH RI RISH RSTK).
  Local Ltac fz_reinv I :=
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (I : INV mx) by (split; [eexists; eassumption|]; repeat (split; [assumption|]); assumption) end.
  Lemma fz_adler_tail : forall off m1 (x1 x5 x6 x7 x12 x13 x14 x15 x16 x17 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= off <= n -> n - off < 2^29 -> INV m1 ->
    evtF asegs RNG (POST 0)
      (MS (mkR x1 (Z_to_bv 64 (SP + -112)) gp tp x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 D) (Z_to_bv 64 (adler_spec 1 (fz_pre bs off))) (Z_to_bv 64 off)
               x12 x13 x14 x15 x16 x17 (Z_to_bv 64 1) (Z_to_bv 64 n) x20 (Z_to_bv 64 (n - off)) x22 x23 x24 x25 (Z_to_bv 64 4294967295) x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 0x80768) fc None m1 (seg_rom asegs)).
  Proof using All.
    intros off m1 x1 x5 x6 x7 x12 x13 x14 x15 x16 x17 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 OFF RL INV1.
    pose proof INV1 as ([junk FRM] & ST & MU & WM & MI & BY & GOT & SHB).
    pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (zb_length bs) as ZBL.
    pose proof (fz_adler_range bs off) as AR0.
    pose proof (CTXA fz_bufZ m1 off (n - off) INV1 ltac:(lia) ltac:(lia) ltac:(lia)) as BUF1.
    zstep.
    setreg 10 (Z_to_bv 64 (adler_spec 1 (fz_pre bs off))) ltac:(f_equal; symmetry; apply land_M32_small; lia).
    do 3 zstep.
    call_sp (ADLZ_u RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (adler_spec 1 (fz_pre bs off)) (D + off) (fz_chunk bs off (n - off)));
      [exact MI| exact ST| lia| exact KLO| exact GOT| exact SHB| reflexivity| lia| reflexivity| lia
      | rewrite fz_chunk_length by lia; lia | f_equal; symmetry; apply fz_chunk_length; lia | exact BUF1
      | eapply rng_sub'; [exact RSTK| lia] | ].
    clear INV1 BUF1. fz_reinv INV2.
    rewrite (fz_adler_step bs off (n - off) BF ltac:(lia) ltac:(lia)).
    replace (off + (n - off)) with n by lia. rewrite (fz_pre_all bs n ltac:(lia)).
    pose proof (adler_spec_1_range bs) as ADR. set (AD := adler_spec 1 bs) in *.
    pose proof (CTXA fz_buf_whole _ INV2) as BUFW.
    do 6 zstep.
    call_sp (ADL_u RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 1 D n bs);
      [eassumption| eassumption| lia| exact KLO| eassumption| eassumption| reflexivity| lia| reflexivity| lia| lia
      | reflexivity | lia | rewrite Z.mod_small by lia; lia | exact BUFW
      | eapply rng_sub'; [exact RSTK| lia] | ].
    clear INV2 BUFW. fz_reinv INV3.
    rewrite (fz_adler_whole bs BF). fold AD.
    do 2 zstep. if_false.
    do 2 zstep.
    setreg 9 (Z_to_bv 64 AD) ltac:(f_equal; symmetry; apply land_M32_small; lia).
    do 3 zstep.
    leafcall (adler32_combine_A RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ AD AD n); [eassumption| reflexivity| reflexivity| reflexivity| lia| lia| lia| exact RI| ].
    do 5 zstep.
    leafcall (adler32_combine_A RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ AD AD n); [eassumption| reflexivity| reflexivity| reflexivity| lia| lia| lia| exact RI| ].
    zstep. if_false.
    eapply (CTXA fz_epi). exact INV3.
  Qed.
  Lemma fz_loop2 : forall (k : nat) off q bsz m1 (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    Z.of_nat k >= n - off -> 1 <= bsz <= 255 -> 0 <= q -> off = bsz * q -> off + bsz <= n -> INV m1 ->
    evtF asegs RNG (POST 0)
      (MS (mkR x1 (Z_to_bv 64 (SP + -112)) gp tp x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 D) (Z_to_bv 64 (adler_spec 1 (fz_pre bs off))) x11
               x12 x13 x14 x15 x16 x17 (Z_to_bv 64 1) (Z_to_bv 64 n) (Z_to_bv 64 bsz) (Z_to_bv 64 (n mod bsz)) (Z_to_bv 64 off) x23 x24 x25
               (Z_to_bv 64 4294967295) x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 0x8073c) fc None m1 (seg_rom asegs)).
  Proof using All.
    induction k as [|k IH]; intros off q bsz m1 x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x23 x24 x25 x27 x28 x29 x30 x31
                                   HK BZ Q0 OQ OB INV1; [lia|].
    pose proof INV1 as ([junk FRM] & ST & MU & WM & MI & BY & GOT & SHB).
    pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (zb_length bs) as ZBL.
    assert (OFF0 : 0 <= off) by nia.
    pose proof (fz_adler_range bs off) as AR0.
    pose proof (CTXA fz_bufZ m1 off bsz INV1 ltac:(lia) ltac:(lia) ltac:(lia)) as BUF1.
    zstep.
    setreg 10 (Z_to_bv 64 (adler_spec 1 (fz_pre bs off))) ltac:(f_equal; symmetry; apply land_M32_small; lia).
    do 2 zstep.
    setreg 11 (Z_to_bv 64 off) ltac:(f_equal; symmetry; apply Z.mod_small; lia).
    do 3 zstep.
    call_sp (ADLZ_u RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (adler_spec 1 (fz_pre bs off)) (D + off) (fz_chunk bs off bsz));
      [exact MI| exact ST| lia| exact KLO| exact GOT| exact SHB| reflexivity| lia| reflexivity| lia
      | rewrite fz_chunk_length by lia; lia | f_equal; symmetry; apply fz_chunk_length; lia | exact BUF1
      | eapply rng_sub'; [exact RSTK| lia] | ].
    clear INV1 BUF1. fz_reinv INV2.
    rewrite (fz_adler_step bs off bsz BF ltac:(lia) ltac:(lia)).
    do 2 zstep.
    setreg 11 (Z_to_bv 64 (bsz + (off + bsz))) ltac:(f_equal; symmetry; apply swrap32_small; lia).
    zstep.
    if_cases KL; zify_cond KL.
    -
      eapply (IH (off + bsz) (q + 1) bsz); [lia|lia|lia|lia|lia|exact INV2].
    -
      do 2 zstep.
      setreg 11 (Z_to_bv 64 (off + bsz)) ltac:(f_equal; symmetry; apply Z.mod_small; lia).
      replace (n mod bsz) with (n - (off + bsz)) by (symmetry; apply (fz_tail_len n bsz (q + 1) (off + bsz)); lia).
      eapply fz_adler_tail; [lia|lia|exact INV2].
  Qed.
End P.
End FuzzA_b.
Module FuzzA_c.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Arr Bytes.
Import Arr Bytes MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require Import CkTables CkModel CkMathCrc CkMathAdler CkWalk CkHarness.
Import AsanChecksumImageAndStatements.CkAImg.
Import AsanChecksumImageAndStatements.CkAShadow.
Import C7_3.CkAShadow.
Import AsanChecksumImageAndStatements.CkAIface.
Import C78.CrcATac C7_13.CkAKit C78.FuzzAGlue C7.FuzzA_a C7.FuzzA_b.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac acc_hint ::= acc_hint_shrng.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Unset Keyed Unification.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C7_1.Defaults_Step.addr_diff_default E A.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C7_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.ZifyLit.zify_pre_extra ::= idtac.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C7_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C7_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Lemma remu_mach : forall a b, 0 <= a < 2^64 -> 0 < b < 2^64 ->
  mul_div M_REMU (Z_to_bv 64 a) (Z_to_bv 64 b) = Z_to_bv 64 (a mod b).
Proof.
  intros a b Ha Hb. unfold mul_div.
  assert (EB : bv_unsigned (Z_to_bv 64 b) = b) by (apply unsigned_lit; lia).
  assert (EA : bv_unsigned (Z_to_bv 64 a) = a) by (apply unsigned_lit; lia).
  rewrite EB. destruct (Z.eqb_spec b 0); [lia|].
  apply bv_eq. rewrite bv_modu_unsigned, EA, EB.
  rewrite unsigned_lit; [reflexivity|]. pose proof (Z.mod_pos_bound a b ltac:(lia)). lia.
Qed.
Section P.
  Variables (RNG : footprint)
            (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
            (FR : bvmap 5 word) (fc : bv 32) (m : amem) (lo : Z) (D n : Z) (bs : list Z).
  Hypothesis LOS : lo <= bv_unsigned sp - 272.
  Hypothesis KLO : KHIGH <= lo.
  Hypothesis D1 : 1 <= D.
  Hypothesis NL : Z.of_nat (length bs) = n.
  Hypothesis DLO : D + n <= lo.
  Hypothesis BF : Forall (fun b => 0 <= b < 256) bs.
  Hypothesis UNP : unpoisoned m D (D + n).
  Hypothesis RB : rng RNG D n.
  Hypothesis RS : shrng RNG D (D + n).
  Hypothesis CKSH : ck_sh m.
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RISH : rng_aimg_sh RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Hypothesis NR : 1 <= n <= 2^20.
  Hypothesis CRC32Z : crc32_z_stmtA.
  Hypothesis CRC32 : crc32_stmtA.
  Hypothesis CRC32N : crc32_null_stmtA.
  Hypothesis COMB : crc32_combine_stmtA.
  Hypothesis GEN : crc32_combine_gen_stmtA.
  Hypothesis OP : crc32_combine_op_stmtA.
  Notation SP := (bv_unsigned sp).
  Notation POST res := (ck_postA 272 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc res lo m).
  Notation INV := (fz_INV sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m lo D bs).
  Notation CTXA L := (L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc m lo D n bs
                        LOS KLO D1 NL DLO BF UNP RB RS CKSH RI RISH RSTK).
  Notation CTXB L := (L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc m lo D n bs
                        LOS KLO D1 NL DLO BF UNP RB RS CKSH RI RISH RSTK NR).
  Local Ltac fz_reinv I :=
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (I : INV mx) by (split; [eexists; eassumption|]; repeat (split; [assumption|]); assumption) end.
  Lemma fz_mid : forall off q bsz m1 (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x21 x24 x25 x27 x28 x29 x30 x31 : word),
    1 <= bsz <= 255 -> 0 <= q -> off = bsz * q -> off <= n -> n < off + bsz -> INV m1 ->
    evtF asegs RNG (POST 0)
      (MS (mkR x1 (Z_to_bv 64 (SP + -112)) gp tp x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 D) (Z_to_bv 64 off) x11
               x12 x13 x14 x15 x16 x17 (Z_to_bv 64 1) (Z_to_bv 64 n) (Z_to_bv 64 bsz) x21 (Z_to_bv 64 0)
               (Z_to_bv 64 (crc32_spec 0 (fz_pre bs off))) x24 x25 (Z_to_bv 64 4294967295) x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 0x80664) fc None m1 (seg_rom asegs)).
  Proof using All.
    intros off q bsz m1 x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x21 x24 x25 x27 x28 x29 x30 x31 BZ Q0 OQ OL OH INV1.
    pose proof INV1 as ([junk FRM] & ST & MU & WM & MI & BY & GOT & SHB).
    pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (zb_length bs) as ZBL.
    assert (OFF0 : 0 <= off) by nia.
    pose proof (fz_crc_range bs off BF) as CR0.
    pose proof (CTXA fz_bufZ m1 off (n - off) INV1 ltac:(lia) ltac:(lia) ltac:(lia)) as BUF1.
    pose proof (CTXA fz_cksh m1 INV1) as SH1.
    assert (TL : n mod bsz = n - off) by (apply (fz_tail_len n bsz q off); lia).
    do 2 zstep.
    rewrite (remu_mach n bsz ltac:(lia) ltac:(lia)).
    do 3 zstep.
    call_sp (CRC32Z_u CRC32Z RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (crc32_spec 0 (fz_pre bs off)) (D + off) (fz_chunk bs off (n - off)));
      [exact MI| exact ST| lia| exact KLO| exact GOT| exact SHB| exact SH1| reflexivity| lia| reflexivity| lia
      | rewrite fz_chunk_length by lia; lia | f_equal; rewrite fz_chunk_length by lia; exact TL | exact BUF1
      | eapply rng_sub'; [exact RSTK| lia] | ].
    clear INV1 BUF1 SH1. fz_reinv INV2. pose proof (CTXA fz_cksh _ INV2) as SH2.
    rewrite (fz_crc_step (D + off) bs off (n - off) BF ltac:(lia) ltac:(lia)).
    replace (off + (n - off)) with n by lia. rewrite (fz_pre_all bs n ltac:(lia)).
    pose proof (crc32_spec_range 0 bs BF) as CRR. set (CRC := crc32_spec 0 bs) in *.
    pose proof (CTXA fz_buf_whole _ INV2) as BUFW.
    do 6 zstep.
    call_sp (CRC32_u CRC32 RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0 D n bs);
      [eassumption| eassumption| lia| exact KLO| eassumption| eassumption| exact SH2| reflexivity| lia| reflexivity| lia| lia
      | reflexivity | lia | rewrite Z.mod_small by lia; lia | exact BUFW
      | eapply rng_sub'; [exact RSTK| lia] | ].
    clear INV2 BUFW SH2. fz_reinv INV3. pose proof (CTXA fz_cksh _ INV3) as SH3.
    rewrite (fz_crc_whole D bs BF). fold CRC.
    do 2 zstep. if_false.
    do 2 zstep.
    setreg 22 (Z_to_bv 64 CRC) ltac:(f_equal; symmetry; apply land_M32_small; lia).
    do 4 zstep.
    call_sp (COMB_u COMB RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CRC CRC n); [eassumption| eassumption| lia| exact KLO| eassumption| eassumption| eassumption| reflexivity| reflexivity| reflexivity| lia| lia| lia| eapply rng_sub'; [exact RSTK| lia] | ].
    clear INV3 SH3. fz_reinv INV4. pose proof (CTXA fz_cksh _ INV4) as SH4.
    do 5 zstep.
    call_sp (COMB_u COMB RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CRC CRC n); [eassumption| eassumption| lia| exact KLO| eassumption| eassumption| eassumption| reflexivity| reflexivity| reflexivity| lia| lia| lia| eapply rng_sub'; [exact RSTK| lia] | ].
    clear INV4 SH4. fz_reinv INV5. pose proof (CTXA fz_cksh _ INV5) as SH5.
    zstep. if_false.
    do 2 zstep.
    call_sp (GEN_u GEN RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n);
      [eassumption| eassumption| lia| exact KLO| eassumption| eassumption| eassumption| reflexivity| lia| eapply rng_sub'; [exact RSTK| lia] | ].
    clear INV5 SH5. fz_reinv INV6. pose proof (CTXA fz_cksh _ INV6) as SH6.
    pose proof (crc32_combine_gen_range n) as OPR. pose proof (crc32_combine_gen_nz n ltac:(lia)) as NZ2.
    set (OP2 := crc32_combine_gen n) in *. assert (EOP2 : OP2 = crc32_combine_gen n) by reflexivity. clearbody OP2.
    zstep.
    setreg 24 (Z_to_bv 64 OP2) ltac:(f_equal; symmetry; apply land_M32_small; lia).
    do 4 zstep.
    leafcall (OP RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CRC CRC OP2); [reflexivity| reflexivity| reflexivity| lia| lia| lia| exact NZ2| ].
    do 5 zstep.
    leafcall (OP RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CRC CRC OP2); [reflexivity| reflexivity| reflexivity| lia| lia| lia| exact NZ2| ].
    zstep. if_false.
    do 4 zstep.
    call_sp (COMB_u COMB RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CRC CRC n); [eassumption| eassumption| lia| exact KLO| eassumption| eassumption| eassumption| reflexivity| reflexivity| reflexivity| lia| lia| lia| eapply rng_sub'; [exact RSTK| lia] | ].
    clear INV6 SH6. fz_reinv INV7.
    rewrite (harness_assert5 CRC CRC n eq_refl). rewrite <- EOP2.
    do 5 zstep.
    leafcall (OP RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CRC CRC OP2); [reflexivity| reflexivity| reflexivity| lia| lia| lia| exact NZ2| ].
    zstep. if_false.
    zstep.
    if_cases KB; zify_cond KB.
    -
      do 2 zstep.
      pose proof (CTXB fz_loop2 (Z.to_nat n) 0 0 bsz) as HL. rewrite fz_pre_0, harness_adler_init in HL.
      eapply HL; [lia|lia|lia|lia|lia|exact INV7].
    -
      do 3 zstep.
      pose proof (CTXB fz_adler_tail 0) as HT. rewrite fz_pre_0, harness_adler_init, Z.sub_0_r in HT.
      replace (n mod bsz) with n by (symmetry; apply Z.mod_small; lia).
      eapply HT; [lia|lia|exact INV7].
  Qed.
End P.
End FuzzA_c.
Module FuzzA_d.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Arr Bytes.
Import Arr Bytes MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require Import CkTables CkModel CkMathCrc CkMathAdler CkWalk CkHarness.
Import AsanChecksumImageAndStatements.CkAImg.
Import AsanChecksumImageAndStatements.CkATables.
Import C7_3.CkATables.
Import AsanChecksumImageAndStatements.CkAShadow.
Import C7_3.CkAShadow.
Import AsanChecksumImageAndStatements.CkAIface.
Import C78.CrcATac C7_13.CkAKit C78.FuzzAGlue C7.FuzzA_a C7.FuzzA_b C7.FuzzA_c.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac acc_hint ::= acc_hint_shrng.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Unset Keyed Unification.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C7_1.Defaults_Step.addr_diff_default E A.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C7_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.ZifyLit.zify_pre_extra ::= idtac.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C7_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C7_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section P.
  Variables (RNG : footprint)
            (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
            (FR : bvmap 5 word) (fc : bv 32) (m : amem) (lo : Z) (D n : Z) (bs : list Z).
  Hypothesis LOS : lo <= bv_unsigned sp - 272.
  Hypothesis KLO : KHIGH <= lo.
  Hypothesis D1 : 1 <= D.
  Hypothesis NL : Z.of_nat (length bs) = n.
  Hypothesis DLO : D + n <= lo.
  Hypothesis BF : Forall (fun b => 0 <= b < 256) bs.
  Hypothesis UNP : unpoisoned m D (D + n).
  Hypothesis RB : rng RNG D n.
  Hypothesis RS : shrng RNG D (D + n).
  Hypothesis CKSH : ck_sh m.
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RISH : rng_aimg_sh RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Hypothesis NR : 1 <= n <= 2^20.
  Hypothesis CRC32Z : crc32_z_stmtA.
  Hypothesis CRC32 : crc32_stmtA.
  Hypothesis CRC32N : crc32_null_stmtA.
  Hypothesis COMB : crc32_combine_stmtA.
  Hypothesis GEN : crc32_combine_gen_stmtA.
  Hypothesis OP : crc32_combine_op_stmtA.
  Notation SP := (bv_unsigned sp).
  Notation W := [(SP - 272, SP)].
  Notation POST res := (ck_postA 272 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc res lo m).
  Notation INV := (fz_INV sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m lo D bs).
  Notation CTXA L := (L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc m lo D n bs
                        LOS KLO D1 NL DLO BF UNP RB RS CKSH RI RISH RSTK).
  Notation CTXC L := (L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc m lo D n bs
                        LOS KLO D1 NL DLO BF UNP RB RS CKSH RI RISH RSTK NR CRC32Z CRC32 CRC32N COMB GEN OP).
  Local Ltac fz_reinv I :=
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (I : INV mx) by (split; [eexists; eassumption|]; repeat (split; [assumption|]); assumption) end.
  Lemma fz_loop1 : forall (k : nat) off q bsz m1 (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x24 x27 x28 x29 x30 x31 : word),
    Z.of_nat k > n - off -> 1 <= bsz <= 255 -> 0 <= q -> off = bsz * q -> off <= n -> INV m1 ->
    evtF asegs RNG (POST 0)
      (MS (mkR x1 (Z_to_bv 64 (SP + -112)) gp tp x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 D) x10 x11
               x12 x13 x14 x15 x16 x17 (Z_to_bv 64 1) (Z_to_bv 64 n) (Z_to_bv 64 bsz) (Z_to_bv 64 (crc32_combine_gen bsz)) (Z_to_bv 64 0)
               (Z_to_bv 64 (crc32_spec 0 (fz_pre bs off))) x24 (Z_to_bv 64 off) (Z_to_bv 64 4294967295) x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 0x805e0) fc None m1 (seg_rom asegs)).
  Proof using All.
    induction k as [|k IH]; intros off q bsz m1 x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x24 x27 x28 x29 x30 x31
                                   HK BZ Q0 OQ OL INV1.
    { exfalso. lia. }
    pose proof (crc32_combine_gen_range bsz) as OPR. pose proof (crc32_combine_gen_nz bsz ltac:(lia)) as NZ1.
    remember (crc32_combine_gen bsz) as OPG eqn:EOPG in *.
    pose proof INV1 as ([junk FRM] & ST & MU & WM & MI & BY & GOT & SHB).
    pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (zb_length bs) as ZBL.
    assert (OFF0 : 0 <= off) by nia.
    pose proof (fz_crc_range bs off BF) as CR0.
    do 2 zstep.
    setreg 25 (Z_to_bv 64 (off + bsz)) ltac:(f_equal; symmetry; apply swrap32_small; lia).
    do 2 zstep.
    setreg 10 (Z_to_bv 64 off) ltac:(f_equal; symmetry; apply Z.mod_small; lia).
    zstep.
    if_cases KX; zify_cond KX.
    {
      eapply (CTXC fz_mid off q bsz); [lia|lia|lia|lia|lia|exact INV1]. }
    pose proof (CTXA fz_bufZ m1 off bsz INV1 ltac:(lia) ltac:(lia) ltac:(lia)) as BUF1.
    pose proof (CTXA fz_cksh m1 INV1) as SH1.
    do 5 zstep.
    call_sp (CRC32Z_u CRC32Z RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0 (D + off) (fz_chunk bs off bsz));
      [exact MI| exact ST| lia| exact KLO| exact GOT| exact SHB| exact SH1| reflexivity| lia| reflexivity| lia
      | rewrite fz_chunk_length by lia; lia | f_equal; symmetry; apply fz_chunk_length; lia | exact BUF1
      | eapply rng_sub'; [exact RSTK| lia] | ].
    clear INV1 BUF1 SH1. fz_reinv INV2. pose proof (CTXA fz_cksh _ INV2) as SH2.
    pose proof (CTXA fz_bufZ _ off bsz INV2 ltac:(lia) ltac:(lia) ltac:(lia)) as BUF2.
    pose proof (crc32_z_model_range (D + off) 0 (fz_chunk bs off bsz) (fz_chunk_bytes bs off bsz BF)) as C3R.
    assert (E4 : crc32_combine_op (crc32_spec 0 (fz_pre bs off)) (crc32_z_model (D + off) 0 (fz_chunk bs off bsz)) OPG
                 = crc32_spec 0 (fz_pre bs (off + bsz))).
    { rewrite EOPG. rewrite <- (fz_assert1 (D + off) (D + off) bs off bsz BF ltac:(lia) ltac:(lia) ltac:(lia)).
      apply fz_crc_step; [exact BF| lia| lia]. }
    pose proof (fz_crc_range bs (off + bsz) BF) as CR1.
    set (CRC3 := crc32_z_model (D + off) 0 (fz_chunk bs off bsz)) in *.
    zstep.
    setreg 11 (Z_to_bv 64 CRC3) ltac:(f_equal; symmetry; apply land_M32_small; lia).
    do 3 zstep.
    leafcall (OP RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (crc32_spec 0 (fz_pre bs off)) CRC3 OPG); [reflexivity| reflexivity| reflexivity| lia| lia| lia| exact NZ1| ].
    rewrite E4.
    do 2 zstep.
    setreg 27 (Z_to_bv 64 (crc32_spec 0 (fz_pre bs (off + bsz)))) ltac:(f_equal; symmetry; apply Z.mod_small; lia).
    do 4 zstep.
    call_sp (CRC32Z_u CRC32Z RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (crc32_spec 0 (fz_pre bs off)) (D + off) (fz_chunk bs off bsz));
      [eassumption| eassumption| lia| exact KLO| eassumption| eassumption| exact SH2| reflexivity| lia| reflexivity| lia
      | rewrite fz_chunk_length by lia; lia | f_equal; symmetry; apply fz_chunk_length; lia | exact BUF2
      | eapply rng_sub'; [exact RSTK| lia] | ].
    clear INV2 BUF2 SH2. fz_reinv INV3.
    rewrite (fz_crc_step (D + off) bs off bsz BF ltac:(lia) ltac:(lia)).
    do 2 zstep.
    setreg 10 (Z_to_bv 64 (crc32_spec 0 (fz_pre bs (off + bsz)))) ltac:(f_equal; symmetry; apply Z.mod_small; lia).
    do 2 zstep.
    if_true.
    subst OPG.
    eapply (IH (off + bsz) (q + 1) bsz); [lia|lia|lia|lia|lia|exact INV3].
  Qed.
  Lemma fz_entry : forall (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    mem_inv asegs m -> stk asegs m lo SP -> rt_got m -> rt_shbase m -> bytes_at asegs m D (zb bs) ->
    evtF asegs RNG (POST 0)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 n) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 Symbols.Asan.s_LLVMFuzzerTestOneInput) fc None m (seg_rom asegs)).
  Proof using All.
    intros t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 MI ST GOT SHB BY.
    pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
    pose proof (munch_refl W m) as MU. pose proof (wmono_refl asegs m) as WM.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (zb_length bs) as ZBL.
    carve_frame 112%nat ST.
    do 14 zstep.
    do 9 zstep.
    call_sp (CRC32N_u CRC32N RNG); [exact MI| exact ST| lia| exact KLO| reflexivity| eapply rng_sub'; [exact RSTK| lia] | ].
    do 5 zstep.
    call_sp (ADLN_u RNG); [eassumption| eassumption| lia| exact KLO| eassumption| eassumption| reflexivity| reflexivity| eapply rng_sub'; [exact RSTK| lia] | ].
    do 4 zstep.
    if_cases KS; zify_cond KS. { exfalso. Z.div_mod_to_equations. lia. }
    clear KS.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      destruct (unpoisoned_check_mu W (SP - 272) m mx D (D + n) D 1 UNP MU (fz_W_above sp)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)) as (b & RD & CK & SR);
      pose proof (ck_buf_read mx D bs 0 _ BY ltac:(lia) eq_refl) as RDB
    end.
    rewrite Z.add_0_r in RDB.
    pose proof (bz_range bs 0 BF) as BR.
    do 4 zstep. rewrite sxb_sval. zstep.
    ck_branch 11 0x805a8 CK. clear RD CK SR.
    zstep. zstep. cbv beta. rewrite (bz_val bs 0 BF). clear RDB.
    do 5 zstep.
    set (bsz := bz bs 0 + Z.b2z (bz bs 0 <? 1)) in *.
    assert (BZ : 1 <= bsz <= 255) by (subst bsz; destruct (Z.ltb_spec (bz bs 0) 1); cbn [Z.b2z]; lia).
    fz_reinv INV1. pose proof (CTXA fz_cksh _ INV1) as SH1.
    do 2 zstep.
    call_sp (GEN_u GEN RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bsz);
      [eassumption| eassumption| lia| exact KLO| eassumption| eassumption| exact SH1| reflexivity| lia| eapply rng_sub'; [exact RSTK| lia] | ].
    clear INV1 SH1. fz_reinv INV2.
    pose proof (crc32_combine_gen_range bsz) as OPR.
    remember (crc32_combine_gen bsz) as OPG eqn:EOPG in *.
    do 3 zstep.
    setreg 21 (Z_to_bv 64 OPG) ltac:(f_equal; symmetry; apply Z.mod_small; lia).
    zstep.
    setreg 19 (Z_to_bv 64 n) ltac:(f_equal; rewrite Z.add_0_r; symmetry; apply swrap32_small; lia).
    zstep.
    subst OPG.
    pose proof (fz_loop1 (Z.to_nat (n + 1)) 0 0 bsz) as HL. rewrite fz_pre_0, harness_crc_init in HL.
    eapply HL; [lia|lia|lia|lia|lia|exact INV2].
  Qed.
End P.
Lemma fz_early : crc32_null_stmtA ->
  forall (RNG : footprint)
         (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (FR : bvmap 5 word) (fc : bv 32) (m : amem) (lo : Z) (Dreg nreg : Z),
  mem_inv asegs m -> stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 272 -> KHIGH <= lo ->
  rt_got m -> rt_shbase m -> ck_sh m -> 0 <= nreg < 2^64 -> ~ (1 <= nreg <= 2^20) ->
  rng_aimg RNG -> rng_aimg_sh RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF asegs RNG (ck_postA 272 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc 0 lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 Dreg) (Z_to_bv 64 nreg) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        FR (Z_to_bv 64 Symbols.Asan.s_LLVMFuzzerTestOneInput) fc None m (seg_rom asegs)).
Proof.
  intros CRC32N RNG ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m lo Dreg nreg
         MI ST LOS KLO GOT SHB CKSH NRR NOUT RI RISH RSTK.
  pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
  pose proof (munch_refl [(bv_unsigned sp - 272, bv_unsigned sp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (UNP0 : unpoisoned m lo (lo + 0)) by (replace (lo + 0) with lo by lia; apply unpoisoned_nil; lia).
  assert (RB0 : rng RNG lo 0) by (eapply rng_sub'; [exact RSTK| lia]).
  assert (RS0 : shrng RNG lo (lo + 0)) by (intros H; lia).
  carve_frame 112%nat ST.
  do 14 zstep.
  do 9 zstep.
  call_sp (CRC32N_u CRC32N RNG); [exact MI| exact ST| lia| exact KLO| reflexivity| eapply rng_sub'; [exact RSTK| lia] | ].
  do 5 zstep.
  call_sp (ADLN_u RNG); [eassumption| eassumption| lia| exact KLO| eassumption| eassumption| reflexivity| reflexivity| eapply rng_sub'; [exact RSTK| lia] | ].
  do 4 zstep.
  if_cases KS; zify_cond KS. 2:{ exfalso. Z.div_mod_to_equations. lia. }
  eapply (fz_epi RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc m lo lo 0 []
                 LOS KLO ltac:(lia) eq_refl ltac:(lia) (Forall_nil _) UNP0 RB0 RS0 CKSH RI RISH RSTK).
  split; [eexists; eassumption|]. do 4 (split; [assumption|]). split; [apply bytes_at_nil; lia|]. split; assumption.
Qed.
Theorem ck_fuzz_proofA :
  crc32_z_stmtA -> crc32_stmtA -> crc32_null_stmtA -> crc32_combine_stmtA -> crc32_combine_gen_stmtA -> crc32_combine_op_stmtA ->
  ck_fuzz_stmtA.
Proof.
  intros CRC32Z CRC32 CRC32N COMB GEN OP.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         FR fc m lo D n MI ST LOS KLO GOT SHB CKSH A0 A1 NRR BUF RI RISH RSTK.
  subst a0 a1. unfold CK_FUZZ_STACK in *. unfold ACK_FUZZ.
  destruct (Z_le_dec 1 n) as [L1|L1]; [destruct (Z_le_dec n (2^20)) as [L2|L2]|].
  - destruct (BUF (conj L1 L2)) as (bs & NL & (BY & BF & UNP & RB & RS) & D1 & DLO).
    rewrite NL in UNP, RB, RS.
    eapply (fz_entry RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc m lo D n bs
                     LOS KLO D1 NL DLO BF UNP RB RS CKSH RI RISH RSTK (conj L1 L2) CRC32Z CRC32 CRC32N COMB GEN OP); assumption.
  - eapply (fz_early CRC32N); try eassumption. lia.
  - eapply (fz_early CRC32N); try eassumption. lia.
Qed.
End FuzzA_d.
Module CkA_closed.
From Stdlib Require Import ZArith List Lia.
Import AsanChecksumImageAndStatements.CkAImg AsanChecksumImageAndStatements.CkAIface.
Import C7_3.CrcA_cop C7_3.CrcA_gen C7_3.CrcA_comb C7.CrcA_z C7.FuzzA_d.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Unset Keyed Unification.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C7_1.Defaults_Step.addr_diff_default E A.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C7_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.ZifyLit.zify_pre_extra ::= idtac.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C7_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C7_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Theorem ck_fuzz_A : ck_fuzz_stmtA.
Proof.
  exact (ck_fuzz_proofA crc32_z_proofA crc32_proofA crc32_null_proofA crc32_combine_proofA crc32_combine_gen_proofA crc32_combine_op_proofA).
Qed.
End CkA_closed.
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(Corelib.Init.Datatypes.false).
From LinuxProcessSemantics.LinuxProcessSem Require Fs.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require AcctCore
  AsanMachineSteps_MmapAnswers NodesA.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require BackingAlgebra.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require ProgramModel SizeHist
  AsanInv.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require ModelSafety_Progress PAAsan PTProgItems PAAsanStart
  ModelSafety PTsafeEv.
Module PTsafeMain.
From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Specs Run.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec ITree Nodes Decode.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require AcctCore ExecF ITreeA
  NodesA.
Import AcctCore ExecF ITreeA AsanMachineSteps_MmapAnswers.ModelX AsanMachineSteps_MmapAnswers.MmXfer NodesA.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require BackingAlgebra AsanMainEntry
  MainFactsAsan MainEntry.
Import BackingAlgebra AsanMainEntry.MainExport MainFactsAsan MainEntry.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prelim Monad STree Stdio
  Driver ProgA AsanCtrl AsanCtrlProps SizeHist AsanEmbed AsanProgDeps AsanInv.
Import Prelim OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad STree Stdio
  ProgramModel.Harness ProgramModel.Adapter Driver ProgA AsanCtrl AsanCtrlProps SizeHist AsanEmbed AsanProgDeps
  AsanInv.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require PAAsan PTProgItems PAAsanStart.
Import ModelSafety_Progress.AsanTotal OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck.PAAsan
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck.PTCostItems OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck.PTProgItems
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck.PAAsanStart.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prog.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg AProto.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require PTsafeEv.
Import ModelSafety.PTsafeCore OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck.PTsafeEv
  ModelSafety.PTsafeAlloc ModelSafety.PTsafeOps
  ModelSafety.PTsafeProg ModelSafety.PTsafeMainGen.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Unset Keyed Unification.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C7_1.Defaults_Step.addr_diff_default E A.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C7_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C7_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C7_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Definition K0 : Z := 600959 + 31 * ((2^15 + 3) + (2^14 + 2)) + (2^8 + 2).
Definition NMAXZ : Z := K0 + VMAX / 1024.
Definition NMAX : nat := Z.to_nat NMAXZ.
Lemma NMAX_Z : Z.of_nat NMAX = NMAXZ.
Proof using . ltac2:(PinC.pin_clear []). unfold NMAX. apply Z2Nat.id. vm_compute. discriminate. Qed.
Definition win_pages (SB c : Z) : list word :=
  range_pages (shad (SB + c * K_REGION) - 4096) (shlen UWIN + 4096) ++ range_pages (shad (SB + c * K_REGION + K_FREEARR_OFF)) (shlen K_FREEARR_MAX).
Definition ash_pages (V : nat -> Z) : list word :=
  concat (map (win_pages (a_space_beg0 V)) CLASSES) ++ range_pages (shad (a_ptr_array0 V)) (shlen K_PTRARR_RESERVE).
Definition Ahand (V : nat -> Z) : alw := fun p => bv_unsigned p mod 4096 = 0 /\ aallowed (allow_of ASHOFF V asan_vis) p.
Definition A0 (V : nat -> Z) : alw := aunion (Ahand V) (ash_pages V).
Theorem A0_init : forall V (p : word), bv_unsigned p mod 4096 = 0 -> aallowed (allow_of ASHOFF V asan_vis) p -> A0 V p.
Proof using . ltac2:(PinC.pin_clear [@V]). intros V p Hal Ha. left. split; assumption. Qed.
Lemma shad_div8_loc : forall a, shad a = 2147450880 + a / 8.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold shad, ASHOFF. rewrite Z.shiftr_div_pow2 by lia. reflexivity.
  Qed.
Lemma shad_region_lo : forall SB c, 0 <= shad SB -> 1 <= c -> 4096 <= shad (SB + c * K_REGION) - shad SB.
Proof using . ltac2:(PinC.pin_clear []).
  intros SB c Hs Hc. rewrite !shad_div8_loc.
  assert (SB / 8 + 4096 <= (SB + c * K_REGION) / 8); [| lia].
  replace (SB / 8 + 4096) with ((SB + 4096 * 8) / 8) by (rewrite Z.div_add by lia; reflexivity). apply Z.div_le_mono; [lia| unfold K_REGION; lia].
Qed.
Theorem A0_ashc : forall V c (p : word), bv_unsigned p mod 4096 = 0 -> 1 <= c < K_NUM_CLASSES ->
  shad (a_space_beg0 V + c * K_REGION) - 4096 <= bv_unsigned p < shad (a_space_beg0 V + c * K_REGION) + shlen UWIN ->
  0 <= shad (a_space_beg0 V) -> A0 V p.
Proof using rc. ltac2:(PinC.pin_clear [@rc; @V]).
  intros V c p Hal Hc Hp Hs. right. unfold ash_pages. apply in_app_iff. left.
  apply in_concat. exists (win_pages (a_space_beg0 V) c). split; [apply in_map; apply In_CLASSES; unfold K_NUM_CLASSES in Hc; lia|].
  unfold win_pages. apply in_app_iff. left.
  pose proof (shad_region_lo (a_space_beg0 V) c Hs ltac:(lia)) as LO.
  rewrite <- (ModelSafety.PTsafeAlloc.page_base_of_self 0%nat p Hal). apply range_pages_spec; lia.
Qed.
Lemma HLIM : NLK0 + Z.of_nat NMAX * 4096 <= HLIMIT.
Proof using . ltac2:(PinC.pin_clear []). rewrite NMAX_Z. vm_compute. discriminate. Qed.
Lemma shlen_vals : shlen UWIN + 4096 = 2^27 + 4096 /\ shlen K_FREEARR_MAX = 2^26 /\ shlen K_PTRARR_RESERVE = 2^20.
Proof using . ltac2:(PinC.pin_clear []). repeat split; reflexivity. Qed.
Lemma win_pages_length : forall SB c, 0 <= shad SB -> 1 <= c -> 0 <= SB -> Z.of_nat (length (win_pages SB c)) <= (2^15 + 3) + (2^14 + 2).
Proof using . ltac2:(PinC.pin_clear []).
  intros SB c Hs Hc HSB0. unfold win_pages. rewrite length_app, Nat2Z.inj_add. pose proof shlen_vals as (E1 & E2 & _).
  pose proof (shad_region_lo SB c Hs Hc) as LO.
  pose proof (range_pages_length (shad (SB + c * K_REGION) - 4096) (shlen UWIN + 4096) ltac:(lia) ltac:(rewrite E1; lia)) as L1.
  assert (0 <= shad (SB + c * K_REGION + K_FREEARR_OFF)) as Hf.
  { rewrite shad_div8_loc. pose proof (Z.div_pos (SB + c * K_REGION + K_FREEARR_OFF) 8 ltac:(unfold K_REGION, K_FREEARR_OFF; lia) ltac:(lia)). lia. }
  pose proof (range_pages_length (shad (SB + c * K_REGION + K_FREEARR_OFF)) (shlen K_FREEARR_MAX) Hf ltac:(rewrite E2; lia)) as L2.
  rewrite E1, E2 in *. change ((2^27 + 4096) / 4096) with (2^15 + 1) in L1. change (2^26 / 4096) with (2^14) in L2. lia.
Qed.
Lemma concat_map_length_le : forall (f : Z -> list word) (B : Z) l, (forall c, In c l -> Z.of_nat (length (f c)) <= B) ->
  Z.of_nat (length (concat (map f l))) <= Z.of_nat (length l) * B.
Proof using . ltac2:(PinC.pin_clear []).
  intros f B. induction l as [|c l IH]; intros H; [cbn; lia|]. cbn [map concat length]. rewrite length_app, Nat2Z.inj_add, Nat2Z.inj_succ.
  pose proof (H c (or_introl eq_refl)). specialize (IH ltac:(intros c' Hc'; apply H; right; exact Hc')). lia.
Qed.
Section V.
  Variable V : nat -> Z.
  Hypothesis HP : Forall (pfact_ok V) asan_pure_facts.
  Hypothesis HAT : a_usp0 V - 8388608 = ATOP.
  Local Notation SB := (a_space_beg0 V).
  Local Notation PA := (a_ptr_array0 V).
  Lemma HSB : 0 <= SB /\ SB + K_SPACE_SIZE <= ATOP.
  Proof using rc V HP HAT. ltac2:(PinC.pin_clear [@rc; @V; @HP; @HAT]). pose proof (placement_facts V HP) as (H1 & H2 &
    H3 & H4 & H5 & H6 & H7). unfold a_space_beg0, K_SPACE_SIZE, PRIM_SZ, a_usp0 in *. lia. Qed.
  Lemma HPA : 0 <= PA /\ PA + K_PTRARR_RESERVE <= ATOP.
  Proof using rc V HP HAT. ltac2:(PinC.pin_clear [@rc; @V; @HP; @HAT]). pose proof (placement_facts V HP) as (H1 & H2 &
    H3 & H4 & H5 & H6 & H7). unfold a_ptr_array0, K_PTRARR_RESERVE, PTR_SZ, a_usp0 in *. lia. Qed.
  Lemma SB_al : SB mod 4096 = 0.
  Proof using rc V HP. ltac2:(PinC.pin_clear [@rc; @V; @HP]). pose proof (space_beg0_facts V HP) as (H1 & _). apply
    (Z.mod_divide _ 65536) in H1; [|lia]. destruct H1 as [q Hq]. rewrite Hq.
         replace (q * 65536) with ((q * 16) * 4096) by lia. apply Z.mod_mul. lia. Qed.
  Lemma PA_al : PA mod 4096 = 0.
  Proof using V HP. ltac2:(PinC.pin_clear [@V; @HP]). pose proof (space_beg0_facts V HP) as (_ & _ & H & _). exact H.
    Qed.
  Lemma region_al : forall c, (SB + c * K_REGION) mod 4096 = 0 /\ (SB + c * K_REGION + K_FREEARR_OFF) mod 4096 = 0.
  Proof using rc V HP. ltac2:(PinC.pin_clear [@rc; @V; @HP]).
    intros c. pose proof SB_al as A. split.
    - replace (c * K_REGION) with (c * 1048576 * 4096) by (unfold K_REGION; lia). rewrite Z_mod_plus_full. exact A.
    - replace (SB + c * K_REGION + K_FREEARR_OFF) with (SB + (c * 1048576 + 917504) * 4096) by (unfold K_REGION, K_FREEARR_OFF; lia). rewrite Z_mod_plus_full. exact A.
  Qed.
  Lemma ABASE_SH : forall z',
    ((exists c, 1 <= c <= 31 /\ shad (SB + c * K_REGION) <= z' < shad (SB + c * K_REGION + UWIN))
     \/ (exists c, 1 <= c <= 31 /\ shad (SB + c * K_REGION + K_FREEARR_OFF) <= z' < shad (SB + c * K_REGION + K_FREEARR_OFF + K_FREEARR_MAX))
     \/ shad PA <= z' < shad (PA + K_PTRARR_RESERVE)) -> A0 V (page_base_of z').
  Proof using rc V HP HAT. ltac2:(PinC.pin_clear [@rc; @V; @HP; @HAT]).
    intros z' Hz. right. unfold ash_pages. apply in_or_app.
    pose proof HSB as [S1 S2]. pose proof HPA as [P1 P2].
    pose proof (shad_bounds 0%nat SB ltac:(unfold K_SPACE_SIZE in *; lia)) as SH1.
    pose proof (shad_bounds 0%nat PA ltac:(unfold K_PTRARR_RESERVE in *; lia)) as SH2.
    destruct Hz as [(c & Hc & Hz)|[(c & Hc & Hz)|Hz]].
    - left. apply in_concat. exists (win_pages SB c). split; [apply in_map; apply In_CLASSES; exact Hc|]. unfold win_pages. apply in_or_app. left.
      pose proof (shad_region_lo SB c ltac:(lia) ltac:(lia)) as LO. rewrite (shad8 0%nat _ UWIN (proj1 (region_al c))) in Hz.
      apply range_pages_spec; lia.
    - left. apply in_concat. exists (win_pages SB c). split; [apply in_map; apply In_CLASSES; exact Hc|]. unfold win_pages. apply in_or_app. right.
      rewrite (shad8 0%nat _ K_FREEARR_MAX (proj2 (region_al c))) in Hz.
      apply range_pages_spec; [| lia]. rewrite shad_div8_loc.
      pose proof (Z.div_pos (SB + c * K_REGION + K_FREEARR_OFF) 8 ltac:(unfold K_REGION, K_FREEARR_OFF; lia) ltac:(lia)). lia.
    - right. apply range_pages_spec; try lia. rewrite (shad8 0%nat PA K_PTRARR_RESERVE PA_al) in Hz. lia.
  Qed.
  Lemma A0_abud : forall sp fs mo, amodel V sp fs mo -> abud (A0 V) K0.
  Proof using rc V HP HAT. ltac2:(PinC.pin_clear [@rc; @V; @HP; @HAT; @sp]).
    intros sp fs mo HM. unfold A0, K0.
    pose proof HSB as [S1 S2]. pose proof HPA as [P1 P2]. pose proof shlen_vals as (_ & _ & E2).
    pose proof (shad_bounds 0%nat SB ltac:(unfold K_SPACE_SIZE in *; lia)) as SH1.
    pose proof (shad_bounds 0%nat PA ltac:(unfold K_PTRARR_RESERVE in *; lia)) as SH2.
    assert (HL : Z.of_nat (length (ash_pages V)) <= 31 * ((2^15 + 3) + (2^14 + 2)) + (2^8 + 2)).
    { unfold ash_pages. rewrite length_app, Nat2Z.inj_add.
      pose proof (concat_map_length_le (win_pages SB) ((2^15 + 3) + (2^14 + 2)) CLASSES
                    ltac:(intros c Hc; apply In_CLASSES in Hc; apply win_pages_length; lia)) as HW.
      replace (Z.of_nat (length CLASSES)) with 31 in HW by reflexivity.
      pose proof (range_pages_length (shad PA) (shlen K_PTRARR_RESERVE) ltac:(lia) ltac:(rewrite E2; lia)).
      rewrite E2 in *. change (2^20 / 4096) with (2^8) in *. lia. }
    apply (abud_mono _ (600959 + Z.of_nat (length (ash_pages V)))); [apply abud_union| lia].
    destruct (aallowed_fin (allow_of ASHOFF V asan_vis) (am_allow_wf _ _ _ _ HM)) as (L & ND & HLL & HIN).
    exists L. split; [exact ND|]. split; [| intros p [Hal Ha]; apply HIN; assumption].
    pose proof (am_abytes _ _ _ _ HM) as AB. unfold asan_abytes in AB. change MainEntry.ASHOFF with ASHOFF in AB.
    pose proof (Z.div_le_mono _ _ 4096 ltac:(lia) AB) as AB'. change (2460728320 / 4096) with 600763 in AB'. lia.
  Qed.
End V.
Section Main.
  Variable V : nat -> Z.
  Hypothesis HP : Forall (pfact_ok V) asan_pure_facts.
  Hypothesis HAT : a_usp0 V - 8388608 = ATOP.
  Variable sp : word.
  Hypothesis HSP : atop_of sp = ATOP.
  Local Notation SB := (a_space_beg0 V).
  Local Notation PA := (a_ptr_array0 V).
  Theorem progA_tsafe : forall rs inp mo, amodel V sp (in_fs inp) mo ->
    tsafeA nstepA (nsafeA NMAX) fstepS NMAX (fp_ok (m_vm_lazy (MX mo [])) (A0 V)) (A0 V)
           (progA_tree AAllocAsan (aps_init SB PA (resv_of V) (atop_of sp)) rs (argv_Z (in_argv inp))) (MX mo []).
  Proof using rc V HP HAT sp HSP. ltac2:(PinC.pin_clear [@rc; @V; @HP; @HAT; @sp; @HSP]).
    intros rs inp mo HM. destruct (AI_init V sp (in_fs inp) mo HM HP) as (HAI & _).
    apply (progA_tsafe_gen NMAX SB PA (A0 V) K0 HLIM (ABASE_SH V HP HAT) (HSB V HP HAT) (HPA V HP HAT)).
    - split; [unfold K0; lia|]. rewrite NMAX_Z. unfold NMAXZ. lia.
    - eapply A0_abud; [exact HP| exact HAT| exact HM].
    - exact HAI.
    - exact HSP.
    - reflexivity.
    - reflexivity.
    - unfold QOK. cbn [aps_m aps_init]. rewrite all_chunks_ainit. constructor.
    - cbn [aps_m aps_init]. rewrite acost_ainit. lia.
  Qed.
End Main.
Corollary progA_tsafe_open : forall rs V sp inp mo,
  Forall (pfact_ok V) asan_pure_facts -> a_usp0 V - 8388608 = ATOP -> atop_of sp = ATOP -> amodel V sp (in_fs inp) mo ->
  tsafeA nstepA (nsafeA NMAX) fstepS NMAX (fp_ok (m_vm_lazy (MX mo [])) (A0 V)) (A0 V)
         (progA_tree AAllocAsan (aps_init (a_space_beg0 V) (a_ptr_array0 V) (resv_of V) (atop_of sp)) rs (argv_Z (in_argv inp))) (MX mo []).
Proof using rc. ltac2:(PinC.pin_clear [@rc; @V; @sp; @HP; @HAT; @HSP]). intros rs V sp inp mo HP HAT HSP HM. exact
  (progA_tsafe V HP HAT sp HSP rs inp mo HM). Qed.
End CANSEC1.
End PTsafeMain.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::= SFModel.zs_idioms_sf.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::= SFModel.zs_idioms_sf_in H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land_in e H.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require RunConst.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require AsanMain AMain_asm ARouteW.
Module AsanModelOK.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes InitMem RunConst.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require MainFactsAsan MainEntry.
Import AsanMainEntry.MainExport MainFactsAsan MainEntry.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prog ProgA AsanProgDeps.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require Import PAAsanStart.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require AImg AProto
  AsanOutputAndExit.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.AImg
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.AProto
  AsanOutputAndExit.ADriver_iface.
Import C7_2.AF_atexit C7_2.ADriver_iface.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require Import AsanMain AMain_asm.
Import C7.PTsafeMain.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require ARouteW.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Unset Keyed Unification.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C7_1.Defaults_Step.addr_diff_default E A.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C7_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Section CANSEC1.
Context {rc : runConstT}.
  Lemma model_ok : progA_model_ok PTsafeMain.NMAX PTsafeMain.A0.
  Proof using rc. ltac2:(PinC.pin_clear [@rc]).
    intros en inp w V m ms mo _ _ HM HA. pose proof HM as (_ & _ & PIN & _ & HP & _ & _ & _ & _ & _ & HMOD).
    apply Forall_app in HP as [HP _].
    assert (HAT : a_usp0 V - 8388608 = ATOP).
    { unfold a_usp0. destruct PIN as (_ & _ & _ & USP & _). rewrite USP. exact HA. }
    rewrite <- HA. exact (progA_tsafe_open ASTAGE V (en_sp en) inp mo HP HAT HA HMOD).
  Qed.
End CANSEC1.
Theorem model_ok_all : forall rc : runConstT, @progA_model_ok PTsafeMain.NMAX PTsafeMain.A0 rc.
Proof. exact (fun rc => @model_ok rc). Qed.
Theorem A0_init : A0_init_stmt PTsafeMain.A0.
Proof. exact PTsafeMain.A0_init. Qed.
Theorem asan_walk_of_adrv :
  (forall rc : runConstT, @adrv_stmt PTsafeMain.A0 rc) -> OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck.ARouteW.asan_walk_stmt.
Proof.
  intros ADRV. exists PTsafeMain.NMAX, PTsafeMain.A0. split; [exact ADRV| split; [exact model_ok_all| exact A0_init]].
Qed.
End AsanModelOK.
