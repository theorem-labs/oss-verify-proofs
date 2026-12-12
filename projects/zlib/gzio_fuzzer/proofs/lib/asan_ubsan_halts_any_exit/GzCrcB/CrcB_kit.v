(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac Image ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface ZChecksum DeflateLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit X_atexit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit Z_dimgA ZA_trkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require ZA_trrod.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzW.S1.cks Require CkTables CkXt CkModel CkMathCrc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_CrcB_kit () := KReplay.lz_vm "##AcI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem7mem_inv!sxi6ImageA5bsegs!tsm;ro_bytes_at!s|e6GzCrcB8CrcB_kit9CRCA_CTAB!u$jArr4u32s!tyu7ctab_wsK!y8;4list01I46Stdlib9micromega:ZM!s1';ZArith!t`$00I!srA0K!sr56VarMap1!t8$!{z<Z00I!sb?!t$75Tauto8GFormula04!sh6=Ring!uC+7!sQ'0C!su;5eKind!u^=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr01!#3R=Z!t:F3Op203!sk@!#3rG1K!v4A1!vs<8B!ue&C!z&@CZ!sT$Checker_sound!tB25Logic2eq!yd/!t\3bool!#7$-!sF8!sf3!t$,0!ttA=!tt0C!zt<4findC5!sE&6!|V%6BinInt1Z2le!u7<:comparison!u=>!sL/2!sLH3C!ui76eq_!{Y5!sB%5False!~V4!sC%4True!to4!sB/1!t?89!s{$_!v<?3ad!sC=6of_natC!ui;6length!t'=pow!#7dh5Image@!#9h'b!zr%!t'o:!t',!#:lzB!#:lg!#9u3b!#9u$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Module CT := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzW.S1.cks.CkTables.
Module CX := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzW.S1.cks.CkXt.
Module CM := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzW.S1.cks.CkModel.
Module CC := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzW.S1.cks.CkMathCrc.

Local Notation wz := (Z_to_bv 64).

(** crc32_z's entry, its frame, and the tables in gzio_fuzzer-asan *)
Definition ZA_CRC32_Z : Z := 0x89540.
Definition ZA_CRC32_STACK : Z := 144.
Definition CRCA_CTAB : Z := 0x212e0.
Definition CRCA_BTAB : Z := 0x217e0.

(** ** The model: the braided CRC is the source's [crc32_upd] (GzW.Crc32Iface's lemmas) *)
Lemma xtn_same : forall n c, CX.xtn n c = ZChecksum.xtn n c.
Proof. induction n as [|n IH]; intros c; [reflexivity|]. cbn [CX.xtn ZChecksum.xtn]. rewrite IH. reflexivity. Qed.

Lemma crc_fold_same : forall bs c, CX.crc_fold c bs = ZChecksum.crc_fold c bs.
Proof.
  induction bs as [|b bs IH]; intros c; [reflexivity|].
  unfold CX.crc_fold, ZChecksum.crc_fold in *. cbn [fold_left]. rewrite IH. f_equal.
Qed.

Lemma crc_pre_same : forall c, CM.crc_pre c = Z.lxor (wrap32 c) MASK32.
Proof.
  intros c. unfold CM.crc_pre, CM.M32, wrap32, MASK32. apply Z.bits_inj'. intros n Hn.
  rewrite Z.land_spec, Z.lnot_spec, Z.lxor_spec, Z.land_spec by lia.
  destruct (Z.testbit 4294967295 n), (Z.testbit c n); reflexivity.
Qed.

Lemma crc32_spec_upd : forall c bs, CC.crc32_spec c bs = crc32_upd c bs.
Proof.
  intros c bs. unfold CC.crc32_spec, crc32_upd, crc32_model.
  rewrite crc_pre_same, crc_fold_same. reflexivity.
Qed.

(** ** The tables, read from the image *)
Definition ctab_ws : list word := map wz CT.crc_table.
Definition btab_ws : list word := map wz (concat CT.crc_braid_table).

Ltac crc_rod_tac := intros m MI; apply ro_bytes_at; [exact MI| unfold CRCA_CTAB, CRCA_BTAB; lia
  | vm_compute; intros; discriminate | apply ro_bytes_b_sound; vm_compute; reflexivity].

Lemma rod_ctab : forall m, mem_inv bsegs m -> bytes_at bsegs m CRCA_CTAB (u32s ctab_ws).
Proof. ltac2:(KReplay.run1z (kr_t_CrcB_kit ()) [] "##1&p%1p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1O1S14O1S15!s2%6O1O1g002;Q10Q11Q14!s?%7O1pB1000g002]g003oS18f0O2g005BQ18f1g006XS19g0084S1:g009CS1;O1f0g00:]g00;=S1<!t1$;iQ!s0&<Ig00<gS1=!s5$=EQ!s0'cg00>GS1>!s8'?2g00?QS1?Q1?g00@1S1@g00@QQ1=g00A<S1A!s1&_S1B!tm$B=Q!s;'BdS1C!v-5CBS1DQ!s%&2!s+'!s/%!v8$!s$;S1EO2O4g00CgO7g00DGQ!t|&Q1@!tL$Dif0f2g00E[g00F5S1Fg00FUS1GO2S1Hg00G5S1IQ!s>$GOf0f2O2Q1GO3dg00H;Q1=Q1Bf1O3O4i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00HZS1JQ1BQ1EO2f0i237__arith!sI$3Q!sD&9O2eQ1Ig00I6S1Kg00I\S1Lg00JBS1MO3g00JhQ1KQ1L!s+$Kp-0!xF$KDS1Ng00KaQ1Ni241cn0112400030!s#$i251epB0125g00L=Q1Mf0O6Q!s]$LYQ1Nf0O2i261H!tc$6i271x!sW$7Q1Jg00M8Q!yn$MUg00N5Q17Q1:Q1;O1O2O1!w-$NUQ!xI&!{@$!s3$6!sF$2dg00O2Q18!s['Q19Q1HQ!w;'PO!sB$9!sz+3!wE%O4O8i282MI!tZ$8i291m!s1$9o").
Qed.
Lemma rod_btab : forall m, mem_inv bsegs m -> bytes_at bsegs m CRCA_BTAB (u32s btab_ws).
Proof. ltac2:(KReplay.run1z (kr_t_CrcB_kit ()) [] "##1&p%1p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1O1S14O1S15!s2%6O1O1g002;Q10Q11Q14!s?%7O1pB1000g002]g003oS18f0O2g005BQ18f1g00QfS19g0084S1:g00SBS1;O1f0g00:]g00;=S1<!t1$;iQ!s0&<Ig00<gS1=!s5$=EQ!s0'cg00>GS1>!s8'?2g00?QS1?Q1?g00@1S1@g00@QQ1=g00A<S1A!s1&_S1B!tm$B=Q!s;'BdS1C!v-5CBS1DQ!s%32!s+$!v8$!s$;S1EO2O4g00CgO7g00DGQ!t|&Q1@!tL$Dif0f2g00E[g00F5S1Fg00FUS1GO2S1Hg00G5S1IQ!s>$GOf0f2O2Q1GO3dg00H;Q1=Q1Bf1O3O4i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00HZS1JQ1BQ1EO2f0i237__arith!sI$3Q!sD&9O2eQ1Ig00I6S1Kg00I\S1Lg00JBS1MO3g00JhQ1KQ1L!s+$Kp-0!xF$KDS1Ng00KaQ1Ni241cn0112400030!s#$i251epB0125g00L=Q1Mf0O6Q!s]$LYQ1Nf0O2i261H!tc$6i271x!sW$7Q1Jg00M8Q!yn$MUg00N5Q17Q1:Q1;O1O2O1!w-$NUQ!xI&!{@$!s3$6!sF$2dg00O2Q18!s['Q19Q1HQ!w;'PO!sB$9!sz+3!wE%O4O8i282MI!tZ$8i291m!s1$9o").
Qed.

Lemma ctab_len : length CT.crc_table = 256%nat.
Proof. vm_compute. reflexivity. Qed.
Lemma btab_concat_len : length (concat CT.crc_braid_table) = 1024%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma ctab_nth : forall i, 0 <= i < 256 -> nth_error ctab_ws (Z.to_nat i) = Some (wz (CT.ctab i)).
Proof.
  intros i Hi. unfold ctab_ws, CT.ctab. rewrite nth_error_map.
  rewrite (nth_error_nth' CT.crc_table 0) by (rewrite ctab_len; lia). reflexivity.
Qed.

(** crc_braid_table[k][i] is row-major in the image: entry 256 k + i *)
Definition btab_row_ok (k : Z) : bool :=
  forallb (fun i => Z.eqb (nth (Z.to_nat (256 * k + i)) (concat CT.crc_braid_table) 0) (CT.btab k i)) (zseq 256).
Lemma btab_rows_ok : forallb btab_row_ok (zseq 4) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma btab_nth : forall k i, 0 <= k < 4 -> 0 <= i < 256 ->
  nth_error btab_ws (Z.to_nat (256 * k + i)) = Some (wz (CT.btab k i)).
Proof.
  intros k i Hk Hi. unfold btab_ws. rewrite nth_error_map.
  rewrite (nth_error_nth' _ 0) by (rewrite btab_concat_len; lia).
  pose proof (ZA_trrod.zforall_lt btab_row_ok 4 btab_rows_ok k Hk) as Hr. unfold btab_row_ok in Hr.
  pose proof (ZA_trrod.zforall_lt _ 256 Hr i Hi) as He. cbv beta in He. apply Z.eqb_eq in He. rewrite He. reflexivity.
Qed.

Lemma ctab_range : forall i, 0 <= CT.ctab i < 2^32.
Proof. exact CC.ctab_range. Qed.
Lemma btab_range : forall k i, 0 <= CT.btab k i < 2^32.
Proof. exact CC.btab_range. Qed.

(** ** The statement: the A form of GzW.Crc32Iface's [crc32_stmt] *)
Section Stmt.
Variable RT : rt_sig.

Definition crc32_z_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (v lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz v) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo (bv_unsigned sp).

Definition crc32_z_stmtA : Prop :=
  forall (Σ : rts RT) (lo crc B : Z) (d : list byte)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  mem_inv bsegs m -> client_consts m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  stk bsegs m lo (bv_unsigned sp) -> lo + ZA_CRC32_STACK <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP ->
  0 <= crc < 2^64 -> 0 < B -> B + Z.of_nat (length d) < 2^47 ->
  (B + Z.of_nat (length d) <= lo \/ bv_unsigned sp <= B) ->
  bytes_at bsegs m B d -> acc bsegs m B (Z.of_nat (length d)) ->
  a0 = wz crc -> a1 = wz B -> a2 = wz (Z.of_nat (length d)) ->
  evt bsegs (crc32_z_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               (crc32_upd crc (map (fun b : byte => bv_unsigned b) d)) lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz ZA_CRC32_Z) fc None m (seg_rom bsegs)).

(** crc32(crc, Z_NULL, len) returns 0 (deflateResetKeep's [strm->adler = crc32(0L, Z_NULL, 0)] at wrap 2) *)
Definition crc32_z_null_stmtA : Prop :=
  forall (Σ : rts RT) (lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  mem_inv bsegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  stk bsegs m lo (bv_unsigned sp) -> lo + ZA_CRC32_STACK <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP ->
  a1 = wz 0 ->
  evt bsegs (crc32_z_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 0 lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz ZA_CRC32_Z) fc None m (seg_rom bsegs)).
End Stmt.

(** ** Check tactics (A.Zg_adler32_kitA's [with_regs] / [join], copied) *)
Ltac with_regs tac :=
  lazymatch goal with |- evt _ _ (MS ?R _ _ _ _ _ _) =>
  lazymatch R with
  | TNode
      (TNode (TNode (TNode (TNode (TNode TEmpty (Some ?x31) TEmpty) (Some ?x15) TEmpty) (Some ?x7) (TNode TEmpty (Some ?x23) TEmpty)) (Some ?x3)
                (TNode (TNode TEmpty (Some ?x19) TEmpty) (Some ?x11) (TNode TEmpty (Some ?x27) TEmpty)))
         (Some ?x1) (TNode (TNode (TNode TEmpty (Some ?x17) TEmpty) (Some ?x9) (TNode TEmpty (Some ?x25) TEmpty)) (Some ?x5)
                       (TNode (TNode TEmpty (Some ?x21) TEmpty) (Some ?x13) (TNode TEmpty (Some ?x29) TEmpty))))
      None
      (TNode (TNode (TNode (TNode TEmpty (Some ?x16) TEmpty) (Some ?x8) (TNode TEmpty (Some ?x24) TEmpty)) (Some ?x4)
                    (TNode (TNode TEmpty (Some ?x20) TEmpty) (Some ?x12) (TNode TEmpty (Some ?x28) TEmpty))) (Some ?x2)
         (TNode (TNode (TNode TEmpty (Some ?x18) TEmpty) (Some ?x10) (TNode TEmpty (Some ?x26) TEmpty)) (Some ?x6)
                (TNode (TNode TEmpty (Some ?x22) TEmpty) (Some ?x14) (TNode TEmpty (Some ?x30) TEmpty))))
    => tac x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
  | mkR ?x1 ?x2 ?x3 ?x4 ?x5 ?x6 ?x7 ?x8 ?x9 ?x10 ?x11 ?x12 ?x13 ?x14 ?x15 ?x16 ?x17 ?x18 ?x19 ?x20 ?x21 ?x22 ?x23 ?x24 ?x25 ?x26 ?x27 ?x28 ?x29 ?x30 ?x31
    => tac x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
  end end.

Ltac mkR_lam n x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 :=
  lazymatch n with
  | 5 => constr:(fun y : word => mkR x1 x2 x3 x4 y x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 6 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 y x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 7 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 y x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 8 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 y x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 9 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 y x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 10 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 11 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 y x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 12 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 y x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 13 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 y x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 14 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 y x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 15 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 y x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 16 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 y x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 17 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 y x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 18 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 y x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 19 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 y x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 20 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 y x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 28 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y x29 x30 x31)
  | 29 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 y x30 x31)
  | 30 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 y x31)
  | 31 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 y)
  end.

(** [join n PC]: the walk continues at PC for any value of register n (both outcomes of a check end there) *)
Ltac join n PC :=
  with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
    lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
      let f := mkR_lam n x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 in
      let R := fresh "REST" in
      enough (R : forall y : word, evt sg Q (MS (f y) F (Z_to_bv 64 PC) fc rv mm ro)); [ | intros ?; cbv beta ] end).

Ltac use_rest := lazymatch goal with R : forall y : word, evt _ _ _ |- _ => apply R end.

(** the shadow byte of the buffer's address [a + g], from [acc] on the current memory *)
Ltac az_sh ACC a g RS OK BB :=
  let b := fresh "b" in let SB := fresh "SB" in
  destruct (ACC g ltac:(lia)) as (b & SB & OK);
  assert (BB : 0 <= bv_unsigned b < 8) by (pose proof (bv_unsigned_in_range 8 b); destruct OK as [?H|?H]; lia);
  pose proof (u8ro_read bsegs _ _ [b] 0 b (Z_to_bv 64 (Z.shiftr (a + g) 3 + SHB)) SB eq_refl ltac:(lia)
                ltac:(unfold wa, shad; f_equal; rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; lia)) as RS;
  clear SB.

(** a one-byte check's two outcomes: shadow 0 (bnez falls through), or partial (and 7; blt taken) *)
Ltac sh_cases1 OK :=
  let G0 := fresh "G" in let G1 := fresh "G" in let G2 := fresh "G" in
  destruct OK as [G0 | [G1 G2]]; [ ifF; use_rest | ifT; zs; zs; rewrite land7 by lia; ifT_s; use_rest ].
(** a four-byte check's (and 7; addi 3; blt) *)
Ltac sh_cases4 OK :=
  let G0 := fresh "G" in let G1 := fresh "G" in let G2 := fresh "G" in
  destruct OK as [G0 | [G1 G2]]; [ ifF; use_rest | ifT; zs; zs; zs; rewrite land7 by lia; ifT_s; use_rest ].
