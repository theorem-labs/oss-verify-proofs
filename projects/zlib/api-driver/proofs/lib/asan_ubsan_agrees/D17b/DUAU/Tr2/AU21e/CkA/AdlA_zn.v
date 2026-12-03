(*                         (helper on                     , owner              ; whole text handed over       ):     
   speed edit, proof text only: the side-condition lias of each byte's shadow check (unpoisoned_check_mu) and of ckK's buffer read wrapped in `abstract` (b2: the walk lemma's Qed adl_inner 2.21 s u). NO STATEMENT CHANGED.              's Both-route port follows. *)
(*            (shared C5               , rules                ):                                  ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values).
   PATHS (             ,                      ): the Both package's AU21e.LibA.Shadow / AU21e.Spec.AsanEmbed are      's LibA.Shadow / Spec.AsanEmbed (definitions identical); AU21e.LibA.StepF stays (placed there); paths only. *)
(*                       (both pilot): AdlA_zn re-walked onto the both image (asan + ubsan, trap mode).
   The both code keeps the outer-loop state in four stack slots (sp + 40 = A + i0, + 48 = i0, + 56 = A + i0 + 5552,
   + 64 = n - i0 - 5552; ASan: registers), its constants at sp + 8 / 16 / 24 = 65521 / 5552 / -5552, and checks the
   sixteen pointer increments of every 16-byte turn for overflow (trap at + 0xa00). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrE21.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr Bytes ZBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require Import CkTables CkModel CkMathAdler CkWalk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require Import CkAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require Import CkATables. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require Import CkAShadow. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require Import CkAIface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require Import CkAKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AU21e.CkA Require Import AdlAGlue. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require Import AdlA_zs. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require Import AdlA_zt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AU21e.LibA Require Import StepF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac acc_hint ::= acc_hint_shrng.

(* The frame inside one NMAX block. *)
Definition adl_FRAMEN (sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (v40 v48 v56 v64 : word) (m1 : amem) : Prop := exists j0,
  rw_cells asegs m1 (bv_unsigned sp + -176)
    [CB 8 j0; C8 (Z_to_bv 64 65521); C8 (Z_to_bv 64 5552); C8 (Z_to_bv 64 18446744073709546064); C8 (Z_to_bv 64 AddrAU.p_adler32_z__120);
     C8 v40; C8 v48; C8 v56; C8 v64;
     C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(* The frame at the head of a block: the four state slots are junk. *)
Definition adl_FRAMEN0 (sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m1 : amem) : Prop := exists j0 j40,
  rw_cells asegs m1 (bv_unsigned sp + -176)
    [CB 8 j0; C8 (Z_to_bv 64 65521); C8 (Z_to_bv 64 5552); C8 (Z_to_bv 64 18446744073709546064); C8 (Z_to_bv 64 AddrAU.p_adler32_z__120);
     CB 32 j40;
     C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Lemma adl_FRAMEN_T : forall sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v40 v48 v56 v64 m1,
  adl_FRAMEN sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v40 v48 v56 v64 m1 -> adl_FRAMET sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
Proof.
  intros sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v40 v48 v56 v64 m1 (j0 & F).
  pose proof (rw_cells_merge asegs m1 _ [] [CB 8 j0; C8 (Z_to_bv 64 65521); C8 (Z_to_bv 64 5552); C8 (Z_to_bv 64 18446744073709546064)] _ F) as F1.
  cbn [app] in F1.
  pose proof (rw_cells_merge asegs m1 _ [CB _ _; C8 (Z_to_bv 64 AddrAU.p_adler32_z__120)] [C8 v40; C8 v48; C8 v56] _ F1) as F2.
  cbn [app] in F2.
  pose proof (rw_cells_merge asegs m1 _ [CB _ _; C8 (Z_to_bv 64 AddrAU.p_adler32_z__120); CB _ _] [C8 v64] _ F2) as F3.
  cbn [app] in F3.
  do 3 eexists. exact F3.
Qed.

Lemma adl_FRAMEN_0 : forall sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v40 v48 v56 v64 m1,
  adl_FRAMEN sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v40 v48 v56 v64 m1 -> adl_FRAMEN0 sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
Proof.
  intros sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v40 v48 v56 v64 m1 (j0 & F).
  exists j0, (cells_bytes [C8 v40; C8 v48; C8 v56; C8 v64]).
  exact (rw_cells_merge asegs m1 _ [CB 8 j0; C8 (Z_to_bv 64 65521); C8 (Z_to_bv 64 5552); C8 (Z_to_bv 64 18446744073709546064); C8 (Z_to_bv 64 AddrAU.p_adler32_z__120)]
                        [C8 v40; C8 v48; C8 v56; C8 v64] _ F).
Qed.

Lemma adl_INVN_T : forall sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v40 v48 v56 v64 m lo A bs m1,
  adl_INVG (adl_FRAMEN sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v40 v48 v56 v64) sp m lo A bs m1 ->
  adl_INVG (adl_FRAMET sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) sp m lo A bs m1.
Proof. intros until m1. intros (F & R). split; [eapply adl_FRAMEN_T; exact F| exact R]. Qed.

Lemma adl_INVN_0 : forall sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v40 v48 v56 v64 m lo A bs m1,
  adl_INVG (adl_FRAMEN sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v40 v48 v56 v64) sp m lo A bs m1 ->
  adl_INVG (adl_FRAMEN0 sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) sp m lo A bs m1.
Proof. intros until m1. intros (F & R). split; [eapply adl_FRAMEN_0; exact F| exact R]. Qed.

Section P.
  Variables (RNG : footprint)
            (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
            (FR : bvmap 5 word) (fc : bv 32) (m : amem) (lo : Z) (adler A n : Z) (bs : list Z).
  Hypothesis LOS : lo <= bv_unsigned sp - 176.
  Hypothesis KLO : KHIGH <= lo.
  Hypothesis AR : 0 <= adler < 2^64.
  Hypothesis A1R : 1 <= A.
  Hypothesis NL : Z.of_nat (length bs) = n.
  Hypothesis ALO : A + n <= lo \/ (bv_unsigned sp <= A /\ A + n <= 2^47).
  Hypothesis BF : Forall (fun b => 0 <= b < 256) bs.
  Hypothesis UNP : unpoisoned m A (A + n).
  Hypothesis RB : rng RNG A n.
  Hypothesis RS : shrng RNG A (A + n).
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).

  Notation SP := (bv_unsigned sp).
  Notation W := [(SP - 176, SP)].
  Notation POST res := (ck_postA 176 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc res lo m).
  Notation FRAMET := (adl_FRAMET sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  Notation FRAMEN := (adl_FRAMEN sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  Notation INVT := (adl_INVG FRAMET sp m lo A bs).
  Notation INVN v40 v48 v56 v64 := (adl_INVG (FRAMEN v40 v48 v56 v64) sp m lo A bs).
  Notation INVN0 := (adl_INVG (adl_FRAMEN0 sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) sp m lo A bs).
  Notation W_above := (adl_W_above sp).
  Notation CTX L := (L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc m lo adler A n bs
                       LOS KLO AR A1R NL ALO BF UNP RB RS RI RSTK).

  (* one byte of the 16-byte body: the shadow check of byte a, the load of byte ib *)
  Local Ltac ckK m1 MU BY a ib U JOIN :=
    let b := fresh "b" in let RD := fresh "RD" in let CK := fresh "CK" in let SR := fresh "SR" in let RDB := fresh "RDB" in
    destruct (unpoisoned_check_mu W (SP - 176) m m1 A (A + n) a 1 UNP MU W_above
                ltac:(abstract lia) ltac:(abstract lia) ltac:(abstract lia) ltac:(abstract lia) ltac:(abstract lia) ltac:(abstract (Z.div_mod_to_equations; lia))) as (b & RD & CK & SR);
    pose proof (ck_buf_read m1 A bs ib _ BY ltac:(abstract lia) eq_refl) as RDB;
    do 4 zstep; rewrite sxb_sval; zstep; cbv beta; rewrite (bz_val bs ib BF); zstep;
    ck_branch U JOIN CK; clear RD CK SR RDB.

  (*                   tail cut: the proof state of adl_inner after its line "pose proof (bz_range bs (i0 + 16 * q + 7",
     printed by a Show       (                /             ); image numerals as addr! (AddrAU.<symbol> + offset) *)
  Lemma adl_inner_tail : forall (c : nat) (IH : ∀ (k : nat) (i0 q sa sb res : Z) (m1 : amem) (x7 x8 x9 x10 x12 x13 x14 x18 x19 x20 x21 x22 x23 x24 x27 x28 x29 x30 x31 : word), Z.of_nat c = 347 - q → 0 <= q < 347 → 0 <= i0 → i0 + 5552 <= n → 0 <= sa <= 65535 + 255 * (16 * q) → 0 <= sb <= 65535 + 1726479 * (16 * q) → res = adl_inner_res k (5552 - 16 * q) (sa, sb) (skipn (Z.to_nat (i0 + 16 * q)) bs) → INVN (Z_to_bv 64 (A + i0)) (Z_to_bv 64 i0) (Z_to_bv 64 (A + i0 + 5552)) (Z_to_bv 64 (n - i0 - 5552)) m1 → (∀ (sa' sb' : Z) (y1 y6 y7 y8 y9 y10 y12 y13 y14 y16 y18 y19 y20 y21 y22 y23 y24 y27 y28 y29 y30 y31 : word), 0 <= sa' <= 65535 + 255 * 5552 → 0 <= sb' <= 65535 + 1726479 * 5552 → res = adl_blocks_res k (adl_red (sa', sb')) (skipn (Z.to_nat (i0 + 5552)) bs) → evtF asegs RNG (POST res) (ck_entry (addr! (AddrAU.f_adler32_z + 0x168)) y1 (Z_to_bv 64 (SP + -176)) gp tp (Z_to_bv 64 2147450880) y6 y7 y8 y9 y10 (Z_to_bv 64 A) y12 y13 y14 (Z_to_bv 64 sb') y16 (Z_to_bv 64 sa') y18 y19 y20 y21 y22 y23 y24 (Z_to_bv 64 (-16)) (Z_to_bv 64 (-17)) y27 y28 y29 y30 y31 FR fc m1)) → evtF asegs RNG (POST res) (ck_entry (addr! (AddrAU.f_adler32_z + 0x200)) (Z_to_bv 64 (q - 347)) (Z_to_bv 64 (SP + -176)) gp tp (Z_to_bv 64 2147450880) (Z_to_bv 64 (i0 + 16 * q)) x7 x8 x9 x10 (Z_to_bv 64 A) x12 x13 x14 (Z_to_bv 64 sb) (Z_to_bv 64 ((A + (i0 + 16 * q)) ≫ 3 + 2147450880)) (Z_to_bv 64 sa) x18 x19 x20 x21 x22 x23 x24 (Z_to_bv 64 (-16)) (Z_to_bv 64 (-17)) x27 x28 x29 x30 x31 FR fc m1)) (k : nat) (i0 q sa sb res : Z) (m1 : amem) (x7 x8 x9 x10 x12 x13 x14 x18 x19 x20 x21 x22 x23 x24 x27 x28 x29 x30 x31 : word) (HC : Z.of_nat (S c) = 347 - q) (Q0 : 0 <= q < 347) (I0 : 0 <= i0) (IN : i0 + 5552 <= n) (SA : 0 <= sa <= 65535 + 255 * (16 * q)) (SB : 0 <= sb <= 65535 + 1726479 * (16 * q)) (RES : res = adl_inner_res k (5552 - 16 * q) (sa, sb) (skipn (Z.to_nat (i0 + 16 * q)) bs)) (INV1 : INVN (Z_to_bv 64 (A + i0)) (Z_to_bv 64 i0) (Z_to_bv 64 (A + i0 + 5552)) (Z_to_bv 64 (n - i0 - 5552)) m1) (CONT : ∀ (sa' sb' : Z) (y1 y6 y7 y8 y9 y10 y12 y13 y14 y16 y18 y19 y20 y21 y22 y23 y24 y27 y28 y29 y30 y31 : word), 0 <= sa' <= 65535 + 255 * 5552 → 0 <= sb' <= 65535 + 1726479 * 5552 → res = adl_blocks_res k (adl_red (sa', sb')) (skipn (Z.to_nat (i0 + 5552)) bs) → evtF asegs RNG (POST res) (ck_entry (addr! (AddrAU.f_adler32_z + 0x168)) y1 (Z_to_bv 64 (SP + -176)) gp tp (Z_to_bv 64 2147450880) y6 y7 y8 y9 y10 (Z_to_bv 64 A) y12 y13 y14 (Z_to_bv 64 sb') y16 (Z_to_bv 64 sa') y18 y19 y20 y21 y22 y23 y24 (Z_to_bv 64 (-16)) (Z_to_bv 64 (-17)) y27 y28 y29 y30 y31 FR fc m1)) (j0 : list byte) (FRM : rw_cells asegs m1 (SP + -176) [CB 8 j0; C8 (Z_to_bv 64 65521); C8 (Z_to_bv 64 5552); C8 (Z_to_bv 64 18446744073709546064); C8 (Z_to_bv 64 AddrAU.p_adler32_z__120); C8 (Z_to_bv 64 (A + i0)); C8 (Z_to_bv 64 i0); C8 (Z_to_bv 64 (A + i0 + 5552)); C8 (Z_to_bv 64 (n - i0 - 5552)); C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]) (ST : stk asegs m1 lo (SP + -176)) (MU : munch W m m1) (WM : wmono asegs m m1) (MI : mem_inv asegs m1) (BY : bytes_at asegs m1 A (zb bs)) (KLO' : 17594333495296 <= lo) (RSP : 0 <= SP < 18446744073709551616) (LO0 : 0 <= lo) (b : byte) (y : word) (b0 : byte) (y0 : word) (BR0 : 0 <= bz bs (i0 + 16 * q) < 256) (b1 : byte) (y1 : word) (BR1 : 0 <= bz bs (i0 + 16 * q + 1) < 256) (b2 : byte) (y2 : word) (BR2 : 0 <= bz bs (i0 + 16 * q + 2) < 256) (b3 : byte) (y3 : word) (BR3 : 0 <= bz bs (i0 + 16 * q + 3) < 256) (b4 : byte) (y4 : word) (BR4 : 0 <= bz bs (i0 + 16 * q + 4) < 256) (b5 : byte) (y5 : word) (BR5 : 0 <= bz bs (i0 + 16 * q + 5) < 256) (b6 : byte) (y6 : word) (BR6 : 0 <= bz bs (i0 + 16 * q + 6) < 256) (b7 : byte) (y7 : word) (BR7 : 0 <= bz bs (i0 + 16 * q + 7) < 256),
    evtF asegs RNG (POST res) (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 (bz bs (i0 + 16 * q + 7)))) TEmpty) (Some (Z_to_bv 64 sb)) TEmpty) (Some (Z_to_bv 64 (bz bs (i0 + 16 * q + 3)))) (TNode TEmpty (Some x23) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some x19) TEmpty) (Some (Z_to_bv 64 A)) (TNode TEmpty (Some (Z_to_bv 64 (bz bs (i0 + 16 * q + 2)))) TEmpty))) (Some (Z_to_bv 64 (q - 347))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 sa)) TEmpty) (Some y7) (TNode TEmpty (Some (Z_to_bv 64 (-16))) TEmpty)) (Some (Z_to_bv 64 2147450880)) (TNode (TNode TEmpty (Some x21) TEmpty) (Some (Z_to_bv 64 (A + (i0 + 16 * q)))) (TNode TEmpty (Some (Z_to_bv 64 (bz bs (i0 + 16 * q + 5)))) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 ((A + (i0 + 16 * q)) ≫ 3 + 2147450880))) TEmpty) (Some (Z_to_bv 64 (sval b7))) (TNode TEmpty (Some (Z_to_bv 64 (bz bs (i0 + 16 * q + 1)))) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some x20) TEmpty) (Some (Z_to_bv 64 (bz bs (i0 + 16 * q)))) (TNode TEmpty (Some (Z_to_bv 64 (bz bs (i0 + 16 * q + 4)))) TEmpty))) (Some (Z_to_bv 64 (SP + -176))) (TNode (TNode (TNode TEmpty (Some x18) TEmpty) (Some (Z_to_bv 64 ((A + (i0 + 16 * q) + 2) ≫ 3 + 2147450880))) (TNode TEmpty (Some (Z_to_bv 64 (-17))) TEmpty)) (Some (Z_to_bv 64 (i0 + 16 * q))) (TNode (TNode TEmpty (Some x22) TEmpty) (Some (Z_to_bv 64 (A + (i0 + 16 * q) + 8))) (TNode TEmpty (Some (Z_to_bv 64 (bz bs (i0 + 16 * q + 6)))) TEmpty))))) FR (Z_to_bv 64 (addr! (AddrAU.f_adler32_z + 0x344))) fc None m1 (seg_rom asegs)).
  Proof using All.
    intros c IH k i0 q sa sb res m1 x7 x8 x9 x10 x12 x13 x14 x18 x19 x20 x21 x22 x23 x24 x27 x28 x29 x30 x31 HC Q0 I0 IN SA SB RES INV1 CONT j0 FRM ST MU WM MI BY KLO' RSP LO0 b y b0 y0 BR0 b1 y1 BR1 b2 y2 BR2 b3 y3 BR3 b4 y4 BR4 b5 y5 BR5 b6 y6 BR6 b7 y7 BR7.
    ckK m1 MU BY (A + (i0 + 16 * q) + 9) (i0 + 16 * q + 8) 18 (addr! (AddrAU.f_adler32_z + 0x35c)).
    pose proof (bz_range bs (i0 + 16 * q + 8) BF) as BR8.
    ckK m1 MU BY (A + (i0 + 16 * q) + 10) (i0 + 16 * q + 9) 19 (addr! (AddrAU.f_adler32_z + 0x374)).
    pose proof (bz_range bs (i0 + 16 * q + 9) BF) as BR9.
    ckK m1 MU BY (A + (i0 + 16 * q) + 11) (i0 + 16 * q + 10) 20 (addr! (AddrAU.f_adler32_z + 0x38c)).
    pose proof (bz_range bs (i0 + 16 * q + 10) BF) as BR10.
    ckK m1 MU BY (A + (i0 + 16 * q) + 12) (i0 + 16 * q + 11) 21 (addr! (AddrAU.f_adler32_z + 0x3a4)).
    pose proof (bz_range bs (i0 + 16 * q + 11) BF) as BR11.
    ckK m1 MU BY (A + (i0 + 16 * q) + 13) (i0 + 16 * q + 12) 22 (addr! (AddrAU.f_adler32_z + 0x3bc)).
    pose proof (bz_range bs (i0 + 16 * q + 12) BF) as BR12.
    ckK m1 MU BY (A + (i0 + 16 * q) + 14) (i0 + 16 * q + 13) 23 (addr! (AddrAU.f_adler32_z + 0x3d4)).
    pose proof (bz_range bs (i0 + 16 * q + 13) BF) as BR13.
    ckK m1 MU BY (A + (i0 + 16 * q) + 15) (i0 + 16 * q + 14) 14 (addr! (AddrAU.f_adler32_z + 0x3ec)).
    pose proof (bz_range bs (i0 + 16 * q + 14) BF) as BR14.
    (* byte 15 needs no further check *)
    pose proof (ck_buf_read m1 A bs (i0 + 16 * q + 15) _ BY ltac:(lia) eq_refl) as RDB.
    pose proof (bz_range bs (i0 + 16 * q + 15) BF) as BR15.
    zstep. zstep. cbv beta. rewrite (bz_val bs (i0 + 16 * q + 15) BF). clear RDB.
    do 18 zstep. do 17 zstep.
    setreg 1 (Z_to_bv 64 (q + 1 - 347)) ltac:(f_equal; symmetry; apply cnt347; lia).
    replace (5552 - 16 * q) with (5552 - 16 * (q + 1) + 16) in RES by lia.
    rewrite (bz_skipn16 bs (i0 + 16 * q) ltac:(lia) ltac:(lia)) in RES. rewrite adl_inner_res_16 in RES by lia.
    replace (i0 + 16 * q + 16) with (i0 + 16 * (q + 1)) in RES by lia.
    if_cases KB; zify_cond KB.
    - (* another turn *)
      replace (i0 + 16 * q + 16) with (i0 + 16 * (q + 1)) by lia.
      replace (Z.shiftr (A + (i0 + 16 * q)) 3 + 2147450882) with (Z.shiftr (A + (i0 + 16 * (q + 1))) 3 + 2147450880)
        by (replace (A + (i0 + 16 * (q + 1))) with (A + (i0 + 16 * q) + 16) by lia; rewrite shiftr3_add16; lia).
      eapply (IH k i0 (q + 1)); [lia|lia|lia|lia| | | eapply adl_inner_res_eq; [ | | exact RES] |exact INV1|exact CONT]; lia.
    - (* the block is done: to the reduction at + 0x168 *)
      zstep.
      assert (Q346 : q = 346) by lia.
      replace (i0 + 16 * (q + 1)) with (i0 + 5552) in RES by lia.
      replace (5552 - 16 * (q + 1)) with 0 in RES by lia. rewrite adl_inner_res_0 in RES.
      eapply CONT; [ | | eapply adl_blocks_res_red_eq; [ | | exact RES]]; lia.
  Qed.

  (* + 0x200: turn q of the 347 16-byte turns of one NMAX block (ra = q - 347, t1 = i0 + 16 q, a6 = its shadow) *)
  Lemma adl_inner : forall (c k : nat) i0 q sa sb res m1
      (x7 x8 x9 x10 x12 x13 x14 x18 x19 x20 x21 x22 x23 x24 x27 x28 x29 x30 x31 : word),
    Z.of_nat c = 347 - q -> 0 <= q < 347 -> 0 <= i0 -> i0 + 5552 <= n ->
    0 <= sa <= 65535 + 255 * (16 * q) -> 0 <= sb <= 65535 + 1726479 * (16 * q) ->
    res = adl_inner_res k (5552 - 16 * q) (sa, sb) (skipn (Z.to_nat (i0 + 16 * q)) bs) ->
    INVN (Z_to_bv 64 (A + i0)) (Z_to_bv 64 i0) (Z_to_bv 64 (A + i0 + 5552)) (Z_to_bv 64 (n - i0 - 5552)) m1 ->
    (forall sa' sb' (y1 y6 y7 y8 y9 y10 y12 y13 y14 y16 y18 y19 y20 y21 y22 y23 y24 y27 y28 y29 y30 y31 : word),
        0 <= sa' <= 65535 + 255 * 5552 -> 0 <= sb' <= 65535 + 1726479 * 5552 ->
        res = adl_blocks_res k (adl_red (sa', sb')) (skipn (Z.to_nat (i0 + 5552)) bs) ->
        evtF asegs RNG (POST res)
          (MS (mkR y1 (Z_to_bv 64 (SP + -176)) gp tp (Z_to_bv 64 2147450880) y6 y7 y8 y9 y10 (Z_to_bv 64 A) y12 y13 y14
                   (Z_to_bv 64 sb') y16 (Z_to_bv 64 sa') y18 y19 y20 y21 y22 y23 y24 (Z_to_bv 64 (-16)) (Z_to_bv 64 (-17)) y27 y28 y29 y30 y31)
              FR (Z_to_bv 64 (addr! (AddrAU.f_adler32_z + 0x168))) fc None m1 (seg_rom asegs))) ->
    evtF asegs RNG (POST res)
      (MS (mkR (Z_to_bv 64 (q - 347)) (Z_to_bv 64 (SP + -176)) gp tp (Z_to_bv 64 2147450880) (Z_to_bv 64 (i0 + 16 * q)) x7 x8 x9 x10
               (Z_to_bv 64 A) x12 x13 x14
               (Z_to_bv 64 sb) (Z_to_bv 64 (Z.shiftr (A + (i0 + 16 * q)) 3 + 2147450880)) (Z_to_bv 64 sa) x18 x19 x20 x21 x22 x23 x24
               (Z_to_bv 64 (-16)) (Z_to_bv 64 (-17)) x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 (addr! (AddrAU.f_adler32_z + 0x200))) fc None m1 (seg_rom asegs)).
  Proof using All.
    induction c as [|c IH]; intros k i0 q sa sb res m1 x7 x8 x9 x10 x12 x13 x14 x18 x19 x20 x21 x22 x23 x24 x27 x28 x29 x30 x31
                                   HC Q0 I0 IN SA SB RES INV1 CONT; [lia|].
    pose proof INV1 as ((j0 & FRM) & ST & MU & WM & MI & BY).
    pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    (* the sixteen overflow traps of a3 = A + (i0 + 16 q) .. + 16 *)
    zstep. zstep. notrap.
    do 13 (zstep; notrap).
    notrap. notrap.
    (* byte 0's shadow check *)
    destruct (unpoisoned_check_mu W (SP - 176) m m1 A (A + n) (A + (i0 + 16 * q)) 1 UNP MU W_above
                ltac:(abstract lia) ltac:(abstract lia) ltac:(abstract lia) ltac:(abstract lia) ltac:(abstract lia) ltac:(abstract (Z.div_mod_to_equations; lia))) as (b & RD & CK & SR).
    zstep. rewrite sxb_sval. zstep.
    ck_branch 12 (addr! (AddrAU.f_adler32_z + 0x284)) CK. clear RD CK SR.
    ckK m1 MU BY (A + (i0 + 16 * q) + 1) (i0 + 16 * q) 7 (addr! (AddrAU.f_adler32_z + 0x29c)).
    pose proof (bz_range bs (i0 + 16 * q) BF) as BR0.
    ckK m1 MU BY (A + (i0 + 16 * q) + 2) (i0 + 16 * q + 1) 28 (addr! (AddrAU.f_adler32_z + 0x2b4)).
    pose proof (bz_range bs (i0 + 16 * q + 1) BF) as BR1.
    ckK m1 MU BY (A + (i0 + 16 * q) + 3) (i0 + 16 * q + 2) 28 (addr! (AddrAU.f_adler32_z + 0x2cc)).
    pose proof (bz_range bs (i0 + 16 * q + 2) BF) as BR2.
    ckK m1 MU BY (A + (i0 + 16 * q) + 4) (i0 + 16 * q + 3) 29 (addr! (AddrAU.f_adler32_z + 0x2e4)).
    pose proof (bz_range bs (i0 + 16 * q + 3) BF) as BR3.
    ckK m1 MU BY (A + (i0 + 16 * q) + 5) (i0 + 16 * q + 4) 30 (addr! (AddrAU.f_adler32_z + 0x2fc)).
    pose proof (bz_range bs (i0 + 16 * q + 4) BF) as BR4.
    ckK m1 MU BY (A + (i0 + 16 * q) + 6) (i0 + 16 * q + 5) 31 (addr! (AddrAU.f_adler32_z + 0x314)).
    pose proof (bz_range bs (i0 + 16 * q + 5) BF) as BR5.
    ckK m1 MU BY (A + (i0 + 16 * q) + 7) (i0 + 16 * q + 6) 8 (addr! (AddrAU.f_adler32_z + 0x32c)).
    pose proof (bz_range bs (i0 + 16 * q + 6) BF) as BR6.
    ckK m1 MU BY (A + (i0 + 16 * q) + 8) (i0 + 16 * q + 7) 9 (addr! (AddrAU.f_adler32_z + 0x344)).
    pose proof (bz_range bs (i0 + 16 * q + 7) BF) as BR7.
    exact (adl_inner_tail c IH k i0 q sa sb res m1 x7 x8 x9 x10 x12 x13 x14 x18 x19 x20 x21 x22 x23 x24 x27 x28 x29 x30 x31 HC Q0 I0 IN SA SB RES INV1 CONT j0 FRM ST MU WM MI BY KLO' RSP LO0 b y b0 y0 BR0 b1 y1 BR1 b2 y2 BR2 b3 y3 BR3 b4 y4 BR4 b5 y5 BR5 b6 y6 BR6 b7 y7 BR7).
  Qed.

  (* + 0x1d4: the head of an NMAX block (t1 = n - i0, t2 = a2 = A + i0, a4 = i0, t3 = 5552) *)
  Lemma adl_outer : forall (k : nat) i0 sa sb res m1
      (x1 x8 x9 x10 x13 x16 x18 x19 x20 x21 x22 x23 x24 x27 x29 x30 x31 : word),
    Z.of_nat k = (n - i0) / 5552 -> 0 <= i0 -> 5552 <= n - i0 -> 0 <= sa <= 65535 -> 0 <= sb <= 65535 ->
    res = adl_blocks_res k (sa, sb) (skipn (Z.to_nat i0) bs) ->
    INVN0 m1 ->
    evtF asegs RNG (POST res)
      (MS (mkR x1 (Z_to_bv 64 (SP + -176)) gp tp (Z_to_bv 64 2147450880) (Z_to_bv 64 (n - i0)) (Z_to_bv 64 (A + i0)) x8 x9 x10
               (Z_to_bv 64 A) (Z_to_bv 64 (A + i0)) x13 (Z_to_bv 64 i0)
               (Z_to_bv 64 sb) x16 (Z_to_bv 64 sa) x18 x19 x20 x21 x22 x23 x24 (Z_to_bv 64 (-16)) (Z_to_bv 64 (-17)) x27 (Z_to_bv 64 5552) x29 x30 x31)
          FR (Z_to_bv 64 (addr! (AddrAU.f_adler32_z + 0x1d4))) fc None m1 (seg_rom asegs)).
  Proof using All.
    induction k as [|k IH]; intros i0 sa sb res m1 x1 x8 x9 x10 x13 x16 x18 x19 x20 x21 x22 x23 x24 x27 x29 x30 x31
                                   HK I0 N0 SA SB RES INV1.
    { exfalso. Z.div_mod_to_equations. lia. }
    pose proof INV1 as ((j0 & j40 & FRM0) & ST & MU & WM & MI & BY).
    pose proof (rw_cells_split_CB asegs m1 (bv_unsigned sp + -176)
      [CB 8 j0; C8 (Z_to_bv 64 65521); C8 (Z_to_bv 64 5552); C8 (Z_to_bv 64 18446744073709546064); C8 (Z_to_bv 64 AddrAU.p_adler32_z__120)]
      32 j40 _ [8; 8; 8; 8]%nat FRM0 eq_refl) as FRM.
    cbn [app mk_CB_cells] in FRM. clear FRM0.
    pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (zb_length bs) as ZBL.
    do 4 zstep.
    setreg 6 (Z_to_bv 64 (n - i0 - 5552)) ltac:(symmetry; apply sub5552_mach).
    do 2 zstep.
    setreg 7 (Z_to_bv 64 (A + i0 + 5552)) ltac:(first [reflexivity | f_equal; lia]).
    do 2 zstep.
    setreg 16 (Z_to_bv 64 (Z.shiftr (A + (i0 + 16 * 0)) 3 + 2147450880)) ltac:(f_equal; replace (i0 + 16 * 0) with i0 by lia; lia).
    zstep.
    setlit 1 (Z_to_bv 64 (0 - 347)).
    do 2 zstep.
    setreg 6 (Z_to_bv 64 (i0 + 16 * 0)) ltac:(f_equal; lia).
    rewrite adl_blocks_res_S in RES. change NMAX with (5552 - 16 * 0) in RES.
    replace (Z.to_nat i0) with (Z.to_nat (i0 + 16 * 0)) in RES by lia.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (INV2 : INVN (Z_to_bv 64 (A + i0)) (Z_to_bv 64 i0) (Z_to_bv 64 (A + i0 + 5552)) (Z_to_bv 64 (n - i0 - 5552)) mm) end.
    { split; [eexists; exact FRM|]. repeat (split; [assumption|]). assumption. }
    eapply (adl_inner 347 k i0 0); [lia|lia|lia|lia|lia|lia|exact RES|exact INV2| ].
    (* + 0x168: reduce mod BASE, then the next block or the tail *)
    intros sa' sb' y1 y6 y7 y8 y9 y10 y12 y13 y14 y16 y18 y19 y20 y21 y22 y23 y24 y27 y28 y29 y30 y31 SA' SB' RES'.
    do 6 zstep.
    setreg 12 (Z_to_bv 64 (amag_t sa')) ltac:(f_equal; symmetry; apply amag_t_mach; lia).
    zstep.
    setreg 10 (Z_to_bv 64 (amag_t sb')) ltac:(f_equal; symmetry; apply amag_t_mach; lia).
    pose proof (amag_t_range sa' ltac:(lia)) as TRa. pose proof (amag_v_range sa' ltac:(lia)) as VRa.
    pose proof (amag_q_range sa' ltac:(lia)) as QRa. unfold amag_q in QRa.
    pose proof (amag_t_range sb' ltac:(lia)) as TRb. pose proof (amag_v_range sb' ltac:(lia)) as VRb.
    pose proof (amag_q_range sb' ltac:(lia)) as QRb. unfold amag_q in QRb.
    do 15 zstep.
    setreg 17 (Z_to_bv 64 (sa' mod 65521)) ltac:(f_equal; change 65521 with BASE at 1; rewrite <- (amag_mod sa') by lia; unfold amag_q; reflexivity).
    setreg 15 (Z_to_bv 64 (sb' mod 65521)) ltac:(f_equal; change 65521 with BASE at 1; rewrite <- (amag_mod sb') by lia; unfold amag_q; reflexivity).
    pose proof (mod_BASE_range sa') as MRa. pose proof (mod_BASE_range sb') as MRb. unfold BASE in MRa, MRb.
    unfold adl_red in RES'. cbn [fst snd] in RES'.
    do 5 zstep.
    if_cases KE; zify_cond KE; rewrite Z.shiftr_div_pow2 in KE by lia; change (2 ^ 4) with 16 in KE.
    - (* fewer than NMAX left: the tail *)
      assert (K0 : k = 0%nat) by (Z.div_mod_to_equations; lia). rewrite K0 in RES'.
      replace (A + i0 + 5552) with (A + (i0 + 5552)) by lia. replace (n - i0 - 5552) with (n - (i0 + 5552)) by lia.
      eapply (CTX adl_after_blocks); [ | | | |exact RES'| eapply adl_INVN_T; exact INV2]; first [lia | Z.div_mod_to_equations; lia].
    - (* another block *)
      replace (A + i0 + 5552) with (A + (i0 + 5552)) by lia. replace (n - i0 - 5552) with (n - (i0 + 5552)) by lia.
      eapply (IH (i0 + 5552)); [ | | | | |exact RES'| eapply adl_INVN_0; exact INV2]; first [lia | Z.div_mod_to_equations; lia].
  Qed.
End P.
