(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk Arr Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpVm H_serbytes H_seru32 H_serstr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzHandleSU GzqStmtSU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

Definition SU_SER_GZ : Z := AddrUS.f_dsl_serialize.

 
Definition gz_errS (mode err : Z) : Z := if gz_mode_ok mode then err else 0.

 
Definition gz_msgS (p mode err msg : Z) (str : list byte) : option (list Z) :=
  if gzerror_ret AddrUS.a_gzerror_1 AddrUS.a_gzerror_2 p mode err msg =? 0 then None else Some (map bv_unsigned str).

Definition dsl_ser_gz_postSU (x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (sp lo A : Z) (s : list Z) (n p mode past pos skip err msg : Z) (str : list byte)
    (m : mem) : machine_state -> Prop :=
  fun ms' => exists (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (m' : mem),
    ms' = MS (mkR ra (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc ra) fc None m' (seg_rom psegsUS)
    /\ munch [(sp - 112, sp); (A, A + 20)] m m'
    /\ wmono psegsUS m m' /\ mem_inv psegsUS m' /\ stk psegsUS m' lo sp
    /\ scells m' A (s ++ ser_tag 71 ++ ser_u32 n ++ ser_i64 (gzeof_val p mode past) ++ ser_i64 (gztell_val p mode past pos skip)
                     ++ ser_i64 (gz_errS mode err) ++ ser_str (gz_msgS p mode err msg str)).

 
Lemma gzeof_of_tell : forall (m : mem) p mode past pos skip, gztell_cells psegsUS m p mode past pos skip -> gzeof_cells psegsUS m p mode past.
Proof. intros m p mode past pos skip (P0 & P1 & M & PA & _ & _ & _ & CM & CP & _). unfold gzeof_cells. tauto. Qed.

Local Lemma disjoint_from_subGZ : forall W a n a' n', disjoint_from W a n -> a <= a' -> a' + n' <= a + n -> disjoint_from W a' n'.
Proof. induction W as [|[l h] W IH]; cbn; intros a n a' n' D H1 H2; [exact I|]. destruct D as [D1 D2]. split; [lia| eapply IH; eauto]. Qed.

 
Lemma gzq_cells_munch : forall W (m m' : mem) p mode past pos skip err msg,
  gztell_cells psegsUS m p mode past pos skip -> gzerror_cells psegsUS m p mode err msg -> munch W m m' -> wmono psegsUS m m' ->
  disjoint_from W p 248 -> gztell_cells psegsUS m' p mode past pos skip /\ gzerror_cells psegsUS m' p mode err msg.
Proof.
  intros W m m' p mode past pos skip err msg (T0 & T1 & T2 & T3 & T4 & T5 & TP & TM & TA & TS) (E0 & E1 & E2 & E3 & E4 & EM & EE & EG) MU WM D.
  split.
  - unfold gztell_cells. repeat (split; [assumption|]).
    split; [eapply rw_cells_transport; [exact TP| exact MU| exact WM| eapply disjoint_from_subGZ; [exact D| lia| cbn; lia]]|].
    split; [eapply rw_cells_transport; [exact TM| exact MU| exact WM| eapply disjoint_from_subGZ; [exact D| lia| cbn; lia]]|].
    split; [eapply rw_cells_transport; [exact TA| exact MU| exact WM| eapply disjoint_from_subGZ; [exact D| lia| cbn; lia]]|].
    eapply rw_cells_transport; [exact TS| exact MU| exact WM| eapply disjoint_from_subGZ; [exact D| lia| cbn; lia]].
  - unfold gzerror_cells. repeat (split; [assumption|]).
    split; [eapply rw_cells_transport; [exact EM| exact MU| exact WM| eapply disjoint_from_subGZ; [exact D| lia| cbn; lia]]|].
    split; [eapply rw_cells_transport; [exact EE| exact MU| exact WM| eapply disjoint_from_subGZ; [exact D| lia| cbn; lia]]|].
    eapply rw_cells_transport; [exact EG| exact MU| exact WM| eapply disjoint_from_subGZ; [exact D| lia| cbn; lia]].
Qed.

Local Lemma disj_belowGZ : forall W lo A n, Forall (fun iv : Z * Z => lo <= fst iv) W -> A + n <= lo -> disjoint_from W A n.
Proof. induction W as [|[l h] W IH]; cbn; intros lo A n F L; [exact I|]. inversion F as [|? ? F1 F2]; subst. cbn in F1. split; [lia| eapply IH; eauto]. Qed.

 
Lemma gz_str_munch : forall W lo (m m' : mem) r (str slack : list byte),
  (r <> 0 -> bytes_at psegsUS m r (str ++ Z_to_bv 8 0 :: slack) /\ ~ In (Z_to_bv 8 0) str
             /\ ((- (r + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length slack))
             /\ r + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= lo) ->
  munch W m m' -> Forall (fun iv : Z * Z => lo <= fst iv) W ->
  (r <> 0 -> bytes_at psegsUS m' r (str ++ Z_to_bv 8 0 :: slack) /\ ~ In (Z_to_bv 8 0) str
             /\ ((- (r + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length slack))
             /\ r + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= lo).
Proof.
  intros W lo m m' r str slack H MU FW R0. destruct (H R0) as (B & N & A & L). split; [| tauto].
  eapply bytes_at_transport; [exact B| exact MU|]. rewrite length_app. cbn [length].
  eapply disj_belowGZ; [exact FW| lia].
Qed.

 
Lemma gzerror_ret_range : forall p mode err msg, 0 <= msg < 2 ^ 64 ->
  0 <= gzerror_ret AddrUS.a_gzerror_1 AddrUS.a_gzerror_2 p mode err msg < 2 ^ 64.
Proof.
  intros p mode err msg R. unfold gzerror_ret.
  destruct (p =? 0); [lia|]. destruct (negb (gz_mode_ok mode)); [lia|]. destruct (err =? -4); [lia|]. destruct (msg =? 0); lia.
Qed.

Lemma gz_m64_mod : forall x, m64 x = x mod 2 ^ 64.
Proof. intros x. unfold m64. replace ones64 with (Z.ones 64) by reflexivity. apply Z.land_ones. lia. Qed.

Lemma gz_le_bytes_app : forall a b u, le_bytes (a + b) u = le_bytes a u ++ le_bytes b (u / 256 ^ Z.of_nat a).
Proof.
  induction a as [|a IH]; intros b u.
  - cbn [Nat.add le_bytes app]. change (256 ^ Z.of_nat 0) with 1. rewrite Z.div_1_r. reflexivity.
  - cbn [Nat.add le_bytes app]. rewrite IH. f_equal. f_equal. f_equal.
    rewrite Z.div_div; [| lia| apply Z.pow_pos_nonneg; lia]. f_equal.
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity.
Qed.

Lemma gz_le8_split : forall u, le_bytes 8 u = le_bytes 4 u ++ le_bytes 4 (u / 2 ^ 32).
Proof. intros u. change 8%nat with (4 + 4)%nat. rewrite gz_le_bytes_app. change (256 ^ Z.of_nat 4) with (2 ^ 32). reflexivity. Qed.

 
Lemma gz_u32_lo : forall v, ser_u32 (bv_swrap 32 (Z.land v 18446744073709551615 + 0)) = le_bytes 4 (m64 v).
Proof.
  intros v. unfold ser_u32. change (le_bytes 4 (m64 v)) with (ser_u32 (m64 v)). apply ser_u32_mod. rewrite gz_m64_mod, Z.add_0_r.
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 / 2) with 2147483648. change (2 ^ 32) with 4294967296.
  change (2 ^ 64) with 18446744073709551616. Z.div_mod_to_equations; lia.
Qed.

Lemma gz_u32_hi : forall v, ser_u32 (Z.shiftr (bv_signed (Z_to_bv 64 v)) 32) = le_bytes 4 (m64 v / 2 ^ 32).
Proof.
  intros v. change (le_bytes 4 (m64 v / 2 ^ 32)) with (ser_u32 (m64 v / 2 ^ 32)). apply ser_u32_mod. rewrite gz_m64_mod.
  rewrite Z.shiftr_div_pow2 by lia. unfold bv_signed. rewrite Z_to_bv_unsigned. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (18446744073709551616 / 2) with 9223372036854775808.
  change (2 ^ 32) with 4294967296. change (2 ^ 64) with 18446744073709551616. Z.div_mod_to_equations; lia.
Qed.

 
Lemma gz_i64_s32 : forall v, - 2 ^ 31 <= v < 2 ^ 31 -> ser_i64 v = ser_u32 v ++ ser_u32 (Z.shiftr (bv_signed (Z_to_bv 64 v)) 31).
Proof.
  intros v R. unfold ser_i64. rewrite gz_le8_split. f_equal.
  - change (le_bytes 4 (m64 v)) with (ser_u32 (m64 v)). apply ser_u32_mod. rewrite gz_m64_mod. change (2 ^ 64) with 18446744073709551616.
    change (2 ^ 32) with 4294967296. Z.div_mod_to_equations; lia.
  - change (le_bytes 4 (m64 v / 2 ^ 32)) with (ser_u32 (m64 v / 2 ^ 32)). apply ser_u32_mod. rewrite gz_m64_mod.
    rewrite Z.shiftr_div_pow2 by lia. unfold bv_signed. rewrite Z_to_bv_unsigned. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
    change (2 ^ Z.of_N 64) with 18446744073709551616. change (18446744073709551616 / 2) with 9223372036854775808.
    change (2 ^ 31) with 2147483648 in *. change (2 ^ 32) with 4294967296. change (2 ^ 64) with 18446744073709551616.
    Z.div_mod_to_equations; lia.
Qed.

 
Lemma gz_i64_lw : forall e, - 2 ^ 31 <= e < 2 ^ 31 ->
  ser_i64 e = ser_u32 (bv_swrap 32 (bv_unsigned (Z_to_bv 64 e))) ++ ser_u32 (Z.shiftr (bv_signed (sx32 (Z_to_bv 64 e))) 31).
Proof.
  intros e R. rewrite (gz_i64_s32 e R). f_equal.
  - apply ser_u32_mod. rewrite Z_to_bv_unsigned. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
    change (2 ^ Z.of_N 32) with 4294967296. change (2 ^ Z.of_N 64) with 18446744073709551616. change (4294967296 / 2) with 2147483648.
    change (2 ^ 32) with 4294967296. change (2 ^ 31) with 2147483648 in *. Z.div_mod_to_equations; lia.
  - unfold sx32. rewrite Z_to_bv_unsigned. replace (bv_swrap 32 (bv_wrap 64 e)) with e; [reflexivity|].
    unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
    change (2 ^ Z.of_N 32) with 4294967296. change (2 ^ Z.of_N 64) with 18446744073709551616. change (4294967296 / 2) with 2147483648.
    change (2 ^ 31) with 2147483648 in *. Z.div_mod_to_equations; lia.
Qed.

 
Lemma gz_stream_eq : forall s n eof tell e sv, - 2 ^ 31 <= eof < 2 ^ 31 -> - 2 ^ 31 <= e < 2 ^ 31 ->
  (((((((((s ++ map bv_unsigned [Z_to_bv 8 71]) ++ ser_u32 (bv_swrap 32 (Z.land n 18446744073709551615 + 0))) ++ ser_u32 eof)
        ++ ser_u32 (Z.shiftr (bv_signed (Z_to_bv 64 eof)) 31)) ++ ser_u32 (bv_swrap 32 (Z.land tell 18446744073709551615 + 0)))
      ++ ser_u32 (Z.shiftr (bv_signed (Z_to_bv 64 tell)) 32)) ++ ser_u32 (bv_swrap 32 (bv_unsigned (Z_to_bv 64 e))))
    ++ ser_u32 (Z.shiftr (bv_signed (sx32 (Z_to_bv 64 e))) 31)) ++ ser_str sv)
  = s ++ ser_tag 71 ++ ser_u32 n ++ ser_i64 eof ++ ser_i64 tell ++ ser_i64 e ++ ser_str sv.
Proof.
  intros s n eof tell e sv R1 R2.
  assert (Hn : ser_u32 (bv_swrap 32 (Z.land n 18446744073709551615 + 0)) = ser_u32 n).
  { rewrite ser_u32_swrap, Z.add_0_r. apply ser_u32_mod. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
    change (2 ^ 64) with 18446744073709551616. change (2 ^ 32) with 4294967296. Z.div_mod_to_equations; lia. }
  assert (Ht : ser_i64 tell = ser_u32 (bv_swrap 32 (Z.land tell 18446744073709551615 + 0)) ++ ser_u32 (Z.shiftr (bv_signed (Z_to_bv 64 tell)) 32))
    by (unfold ser_i64; rewrite gz_le8_split, gz_u32_lo, gz_u32_hi; reflexivity).
  rewrite Hn, Ht, (gz_i64_s32 eof R1), (gz_i64_lw e R2).
  change (map bv_unsigned [Z_to_bv 8 71]) with [71]. unfold ser_tag, ser_u8. change (71 mod 256) with 71.
  rewrite <- !app_assoc. reflexivity.
Qed.

 
Local Ltac djg :=
  lazymatch goal with |- disjoint_from _ _ (Z.of_nat ?k) => let v := eval vm_compute in (Z.of_nat k) in change (Z.of_nat k) with v | _ => idtac end;
  cbn [disjoint_from app]; repeat rewrite unsigned_lit by lia; lia.

 
Local Ltac acc MUa MUc WMa WMc :=
  eapply munch_trans; [exact MUa| eapply munch_weaken; [| exact MUc]]; unfold sub_fp; cbn [outside]; intros ? ?; repeat split; try exact I; lia.

Section KG.
  Hypothesis GZEOF : GzqStmtSU.gzeof_stmtSU.
  Hypothesis GZTELL : GzqStmtSU.gztell_stmtSU.
  Hypothesis GZERR : GzqStmtSU.gzerror_stmtSU.

   
  Lemma ser_gz_tailSU :
    forall (sp lo A n p mode past pos skip err msg : Z),
    forall (s : list Z),
    forall (str slack : list (bv 8)),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (F : bvmap 5 (bv 64)),
    forall (fc : bv 32),
    forall (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : bv 64),
    forall (LO : Z.le (Z.add lo 112) sp),
    forall (AL : eq (Z.modulo sp 16) 0),
    forall (RA : eq (Z.modulo (bv_unsigned x1) 2) 0),
    forall (A8 : eq (Z.modulo A 8) 0),
    forall (A0 : Z.lt 0 A),
    forall (AB : Z.le (Z.add A 24) (Z.pow 2 64)),
    forall (ASP : Z.le sp A),
    forall (TC : gztell_cells psegsUS m p mode past pos skip),
    forall (EC : gzerror_cells psegsUS m p mode err msg),
    forall (GP : GzHandleSU.gz_ptrU p),
    forall (PB1 : Z.le (Z.add pos skip) GzBoundS.GZ_OFF_MAX),
    forall (PB2 : Z.lt (Z.opp (Z.pow 2 63)) (Z.add pos skip)),
    forall (PLO : Z.le (Z.add p 248) lo),
    forall (STRP : let r := gzerror_ret AddrUS.a_gzerror_1 AddrUS.a_gzerror_2 p mode err msg in forall _ : not (eq r 0), and (bytes_at psegsUS m r (app str (cons (Z_to_bv 8 0) slack))) (and (not (In (Z_to_bv 8 0) str)) (and (Z.le (Z.modulo (Z.opp (Z.add (Z.add r (Z.of_nat (length str))) 1)) 8) (Z.of_nat (length slack))) (Z.le (Z.add (Z.add (Z.add r (Z.of_nat (length str))) 1) (Z.of_nat (length slack))) lo)))),
    forall (LO0 : Z.le 0 lo),
    forall (SPR : and (Z.le 0 sp) (Z.le sp (Z.pow 2 64))),
    forall (junk : list (bv 8)),
    forall (q5 q6 q7 q12 q13 q14 q15 q16 q17 : bv 64),
    forall (m6 : forall _ : bv 64, option (bv 8)),
    forall (MI6 : mem_inv psegsUS m6),
    forall (ST6 : stk psegsUS m6 lo (Z.add sp (-64))),
    forall (SC6 : rw_cells psegsUS m6 A (cons (C8 (Z_to_bv 64 (fnv64 (firstn (Z.to_nat 4194304) (app (app (app (app (app (app s (map bv_unsigned (cons (Z_to_bv 8 71) nil))) (ser_u32 (bv_swrap 32 (Z.add (Z.land n 18446744073709551615) 0)))) (ser_u32 (gzeof_val p mode past))) (ser_u32 (Z.shiftr (bv_signed (Z_to_bv 64 (gzeof_val p mode past))) 31))) (ser_u32 (bv_swrap 32 (Z.add (Z.land (gztell_val p mode past pos skip) 18446744073709551615) 0)))) (ser_u32 (Z.shiftr (bv_signed (Z_to_bv 64 (gztell_val p mode past pos skip))) 32))))))) (cons (C8 (Z_to_bv 64 (Prelim.zlength (firstn (Z.to_nat 4194304) (app (app (app (app (app (app s (map bv_unsigned (cons (Z_to_bv 8 71) nil))) (ser_u32 (bv_swrap 32 (Z.add (Z.land n 18446744073709551615) 0)))) (ser_u32 (gzeof_val p mode past))) (ser_u32 (Z.shiftr (bv_signed (Z_to_bv 64 (gzeof_val p mode past))) 31))) (ser_u32 (bv_swrap 32 (Z.add (Z.land (gztell_val p mode past pos skip) 18446744073709551615) 0)))) (ser_u32 (Z.shiftr (bv_signed (Z_to_bv 64 (gztell_val p mode past pos skip))) 32))))))) (cons (C4 (Z_to_bv 64 (if Z.leb (Prelim.zlength (app (app (app (app (app (app s (map bv_unsigned (cons (Z_to_bv 8 71) nil))) (ser_u32 (bv_swrap 32 (Z.add (Z.land n 18446744073709551615) 0)))) (ser_u32 (gzeof_val p mode past))) (ser_u32 (Z.shiftr (bv_signed (Z_to_bv 64 (gzeof_val p mode past))) 31))) (ser_u32 (bv_swrap 32 (Z.add (Z.land (gztell_val p mode past pos skip) 18446744073709551615) 0)))) (ser_u32 (Z.shiftr (bv_signed (Z_to_bv 64 (gztell_val p mode past pos skip))) 32)))) 4194304 then 0 else 1))) nil)))),
    forall (FR6 : rw_cells psegsUS m6 (Z.add sp (-64)) (cons (C4 (Z_to_bv 64 0)) (cons (CB 12 (firstn 12 (skipn 4 (firstn 24 (firstn 32 (firstn 40 (firstn 48 (firstn 56 junk)))))))) (cons (C1 (Z_to_bv 8 71)) (cons (CB 7 (skipn 13 (skipn 4 (firstn 24 (firstn 32 (firstn 40 (firstn 48 (firstn 56 junk)))))))) (cons (C8 x19) (cons (C8 x18) (cons (C8 x9) (cons (C8 x8) (cons (C8 x1) nil)))))))))),
    forall (MUa6 : munch (cons (pair (Z.sub sp 112) sp) (cons (pair A (Z.add A 20)) nil)) m m6),
    forall (WMa6 : wmono psegsUS m m6),
    forall (TC6 : gztell_cells psegsUS m6 p mode past pos skip),
    forall (EC6 : gzerror_cells psegsUS m6 p mode err msg),
    forall (EP0 : Z.lt 0 p),
    forall (EMR : and (Z.le 0 msg) (Z.lt msg (Z.pow 2 64))),
    forall (E0 : rw_cells psegsUS m6 (Z.add sp (-64)) (cons (C4 (Z_to_bv 64 0)) nil)),
    forall (FRrest : rw_cells psegsUS m6 (Z.add sp (-60)) (cons (CB 12 (firstn 12 (skipn 4 (firstn 24 (firstn 32 (firstn 40 (firstn 48 (firstn 56 junk)))))))) (cons (C1 (Z_to_bv 8 71)) (cons (CB 7 (skipn 13 (skipn 4 (firstn 24 (firstn 32 (firstn 40 (firstn 48 (firstn 56 junk)))))))) (cons (C8 x19) (cons (C8 x18) (cons (C8 x9) (cons (C8 x8) (cons (C8 x1) nil))))))))),
    evt psegsUS (dsl_ser_gz_postSU x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc x1 sp lo A s n p mode past pos skip err msg str m) (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some x31) TEmpty) (Some q15) TEmpty) (Some q7) (TNode TEmpty (Some x23) TEmpty)) (Some x3) (TNode (TNode TEmpty (Some x19) TEmpty) (Some (Z_to_bv 64 (Z.add sp (-64)))) (TNode TEmpty (Some x27) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrUS.f_dsl_serialize + 0x40c)))) (TNode (TNode (TNode TEmpty (Some q17) TEmpty) (Some (Z_to_bv 64 p)) (TNode TEmpty (Some x25) TEmpty)) (Some q5) (TNode (TNode TEmpty (Some x21) TEmpty) (Some q13) (TNode TEmpty (Some x29) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some q16) TEmpty) (Some (Z_to_bv 64 A)) (TNode TEmpty (Some x24) TEmpty)) (Some x4) (TNode (TNode TEmpty (Some x20) TEmpty) (Some q12) (TNode TEmpty (Some x28) TEmpty))) (Some (Z_to_bv 64 (Z.add sp (-64)))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 (gztell_val p mode past pos skip))) TEmpty) (Some (Z_to_bv 64 p)) (TNode TEmpty (Some x26) TEmpty)) (Some q6) (TNode (TNode TEmpty (Some x22) TEmpty) (Some q14) (TNode TEmpty (Some x30) TEmpty))))) F (Z_to_bv 64 AddrUS.f_gzerror) fc None m6 (seg_rom psegsUS)).
  Proof using GZERR.
    intros sp lo A n p mode past pos skip err msg s str slack m F fc x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 LO AL RA A8 A0 AB ASP TC EC GP PB1 PB2 PLO STRP LO0 SPR junk q5 q6 q7 q12 q13 q14 q15 q16 q17 m6 MI6 ST6 SC6 FR6 MUa6 WMa6 TC6 EC6 EP0 EMR E0 FRrest.
    destruct (gz_mode_ok mode) eqn:GM.
    -  
      eapply GZERR; [exact MI6| right; split; [exact EC6| exact GP]
                    | right; split; [lia| split; [lia| split; [clear - AL; Z.div_mod_to_equations; lia| split; [exists (Z_to_bv 64 0); exact E0| right; lia]]]]
                    | intros g11 g12 g13 NS; exfalso; unfold gzerror_stores in NS; rewrite GM in NS;
                      rewrite (proj2 (Z.eqb_neq p 0)), (proj2 (Z.eqb_neq (sp + -64) 0)) in NS by lia; discriminate NS
                    | intros me g11 g12 g13 _ Ee MUe WMe MIg].
      assert (FRr7 : rw_cells psegsUS me (sp + -60) _) by (eapply rw_cells_transport; [exact FRrest| exact MUe| exact WMe| djg]).
      replace (sp + -60) with (sp + -64 + Z.of_nat (cells_size [C4 (Z_to_bv 64 err)])) in FRr7 by (cbn; lia).
      pose proof (proj2 (Startup_kit.rw_cells_app psegsUS me (sp + -64) [C4 (Z_to_bv 64 err)] _) (conj Ee FRr7)) as FRg. cbn [app] in FRg.
      assert (STg : stk psegsUS me lo (sp + -64)) by (eapply stk_transport_disjoint; [exact ST6| exact MUe| exact WMe| djg]).
      assert (SCg : rw_cells psegsUS me A _) by (eapply rw_cells_transport; [exact SC6| exact MUe| exact WMe| djg]).
      assert (MUag : munch [(sp - 112, sp); (A, A + 20)] m me) by acc MUa6 MUe WMa6 WMe.
      assert (WMag : wmono psegsUS m me) by (eapply wmono_trans; eassumption).
      clear FR6 E0 FRrest FRr7 Ee ST6 SC6 MUa6 WMa6 MUe WMe MI6 TC6 EC6.
      rewrite (ret_pc_even (addr! (AddrUS.f_dsl_serialize + 0x40c))) by (cbn; lia).
       
      zstep. zstep. zstep. zstep. zstep.
      eapply evt_cut.
      { eapply (dsl_ser_u32_spec (sp + -64) lo A _ _ _ F fc); [exact MIg| exact STg| lia| clear - AL; Z.div_mod_to_equations; lia| vm_compute; reflexivity
                                                              | exact A8| exact A0| exact AB| right; lia| exact SCg]. }
      intros ms8 PO8. destruct PO8 as (k5 & k6 & k7 & k11 & k12 & k13 & k14 & k15 & k16 & k17 & m8 & -> & MU8 & WM8 & MI8 & ST8 & SC8).
      rewrite (ret_pc_even (addr! (AddrUS.f_dsl_serialize + 0x420))) by (cbn; lia).
      unfold scells in SC8.
      assert (FR8 : rw_cells psegsUS m8 (sp + -64) _) by (eapply rw_cells_transport; [exact FRg| exact MU8| exact WM8| djg]).
      assert (MUa8 : munch [(sp - 112, sp); (A, A + 20)] m m8) by acc MUag MU8 WMag WM8.
      assert (WMa8 : wmono psegsUS m m8) by (eapply wmono_trans; eassumption).
      clear FRg STg MUag WMag MU8 WM8 SCg MIg.
       
      zstep. zstep. zstep.
      eapply evt_cut.
      { eapply (dsl_ser_u32_spec (sp + -64) lo A _ _ m8 F fc); [exact MI8| exact ST8| lia| clear - AL; Z.div_mod_to_equations; lia| vm_compute; reflexivity
                                                              | exact A8| exact A0| exact AB| right; lia| exact SC8]. }
      intros ms9 PO9. destruct PO9 as (j5 & j6 & j7 & j11 & j12 & j13 & j14 & j15 & j16 & j17 & m9 & -> & MU9 & WM9 & MI9 & ST9 & SC9).
      rewrite (ret_pc_even (addr! (AddrUS.f_dsl_serialize + 0x42c))) by (cbn; lia).
      unfold scells in SC9.
      assert (FR9 : rw_cells psegsUS m9 (sp + -64) _) by (eapply rw_cells_transport; [exact FR8| exact MU9| exact WM9| djg]).
      assert (MUa9 : munch [(sp - 112, sp); (A, A + 20)] m m9) by acc MUa8 MU9 WMa8 WM9.
      assert (WMa9 : wmono psegsUS m m9) by (eapply wmono_trans; eassumption).
      clear FR8 ST8 MUa8 WMa8 MU9 WM9 SC8 MI8.
       
      zstep. zstep. zstep.
      cbv zeta in STRP.
      pose proof (gz_str_munch _ lo m m9 _ str slack STRP MUa9 ltac:(repeat constructor; cbn; lia)) as STR9.
      eapply evt_cut.
      { eapply (dsl_ser_str_spec (sp + -64) lo A _ _ str slack m9 F fc);
          [exact MI9| exact ST9| lia| clear - AL; Z.div_mod_to_equations; lia| vm_compute; reflexivity
          | exact A8| exact A0| exact AB| right; lia| exact SC9| apply gzerror_ret_range; exact EMR
          | intros R0; destruct (STR9 R0) as (B & N & AL8 & L8); split; [exact B| split; [exact N| split; [exact AL8| split; [exact L8| left; lia]]]]]. }
      intros ms10 PO10. destruct PO10 as (h5 & h6 & h7 & h11 & h12 & h13 & h14 & h15 & h16 & h17 & h28 & h29 & h30 & h31 & m10 & -> & MU10 & WM10 & MI10 & ST10 & SC10).
      rewrite (ret_pc_even (addr! (AddrUS.f_dsl_serialize + 0x438))) by (cbn; lia).
      unfold scells in SC10.
      assert (FR10 : rw_cells psegsUS m10 (sp + -64) _) by (eapply rw_cells_transport; [exact FR9| exact MU10| exact WM10| djg]).
      assert (MUa10 : munch [(sp - 112, sp); (A, A + 20)] m m10) by acc MUa9 MU10 WMa9 WM10.
      assert (WMa10 : wmono psegsUS m m10) by (eapply wmono_trans; eassumption).
      clear FR9 ST9 MUa9 WMa9 MU10 WM10 SC9 MI9.
       
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      release_frame FR10 ST10 sp. zstep.
      apply evt_done. unfold dsl_ser_gz_postSU. do 15 eexists.
      split; [reflexivity|]. split; [exact MUa10|]. split; [exact WMa10|]. split; [exact MI10|]. split; [exact ST10|].
      unfold scells, gz_errS. rewrite GM.
      pose proof TC as (_ & _ & _ & SPA & _). pose proof EC as (_ & _ & _ & SER & _).
      assert (R1 : - 2 ^ 31 <= gzeof_val p mode past < 2 ^ 31)
        by (unfold gzeof_val; repeat match goal with |- context [if ?b then _ else _] => destruct b end; first [exact SPA | lia]).
      rewrite <- (gz_stream_eq s n (gzeof_val p mode past) (gztell_val p mode past pos skip) err _ R1 SER). exact SC10.
    -  
      eapply GZERR; [exact MI6| right; split; [exact EC6| exact GP]
                    | right; split; [lia| split; [lia| split; [clear - AL; Z.div_mod_to_equations; lia| split; [exists (Z_to_bv 64 0); exact E0| right; lia]]]]
                    | intros g11 g12 g13 _
                    | intros me g11 g12 g13 SS; exfalso; unfold gzerror_stores in SS; rewrite GM, andb_false_r in SS; cbn in SS; discriminate SS].
      clear E0 FRrest TC6 EC6.
      rewrite (ret_pc_even (addr! (AddrUS.f_dsl_serialize + 0x40c))) by (cbn; lia).
       
      zstep. zstep. zstep. zstep. zstep.
      eapply evt_cut.
      { eapply (dsl_ser_u32_spec (sp + -64) lo A _ _ m6 F fc); [exact MI6| exact ST6| lia| clear - AL; Z.div_mod_to_equations; lia| vm_compute; reflexivity
                                                               | exact A8| exact A0| exact AB| right; lia| exact SC6]. }
      intros ms8 PO8. destruct PO8 as (k5 & k6 & k7 & k11 & k12 & k13 & k14 & k15 & k16 & k17 & m8 & -> & MU8 & WM8 & MI8 & ST8 & SC8).
      rewrite (ret_pc_even (addr! (AddrUS.f_dsl_serialize + 0x420))) by (cbn; lia).
      unfold scells in SC8.
      assert (FR8 : rw_cells psegsUS m8 (sp + -64) _) by (eapply rw_cells_transport; [exact FR6| exact MU8| exact WM8| djg]).
      assert (MUa8 : munch [(sp - 112, sp); (A, A + 20)] m m8) by acc MUa6 MU8 WMa6 WM8.
      assert (WMa8 : wmono psegsUS m m8) by (eapply wmono_trans; eassumption).
      clear FR6 ST6 MUa6 WMa6 MU8 WM8 SC6 MI6.
       
      zstep. zstep. zstep.
      eapply evt_cut.
      { eapply (dsl_ser_u32_spec (sp + -64) lo A _ _ m8 F fc); [exact MI8| exact ST8| lia| clear - AL; Z.div_mod_to_equations; lia| vm_compute; reflexivity
                                                               | exact A8| exact A0| exact AB| right; lia| exact SC8]. }
      intros ms9 PO9. destruct PO9 as (j5 & j6 & j7 & j11 & j12 & j13 & j14 & j15 & j16 & j17 & m9 & -> & MU9 & WM9 & MI9 & ST9 & SC9).
      rewrite (ret_pc_even (addr! (AddrUS.f_dsl_serialize + 0x42c))) by (cbn; lia).
      unfold scells in SC9.
      assert (FR9 : rw_cells psegsUS m9 (sp + -64) _) by (eapply rw_cells_transport; [exact FR8| exact MU9| exact WM9| djg]).
      assert (MUa9 : munch [(sp - 112, sp); (A, A + 20)] m m9) by acc MUa8 MU9 WMa8 WM9.
      assert (WMa9 : wmono psegsUS m m9) by (eapply wmono_trans; eassumption).
      clear FR8 ST8 MUa8 WMa8 MU9 WM9 SC8 MI8.
       
      zstep. zstep. zstep.
      cbv zeta in STRP.
      pose proof (gz_str_munch _ lo m m9 _ str slack STRP MUa9 ltac:(repeat constructor; cbn; lia)) as STR9.
      eapply evt_cut.
      { eapply (dsl_ser_str_spec (sp + -64) lo A _ _ str slack m9 F fc);
          [exact MI9| exact ST9| lia| clear - AL; Z.div_mod_to_equations; lia| vm_compute; reflexivity
          | exact A8| exact A0| exact AB| right; lia| exact SC9| apply gzerror_ret_range; exact EMR
          | intros R0; destruct (STR9 R0) as (B & N & AL8 & L8); split; [exact B| split; [exact N| split; [exact AL8| split; [exact L8| left; lia]]]]]. }
      intros ms10 PO10. destruct PO10 as (h5 & h6 & h7 & h11 & h12 & h13 & h14 & h15 & h16 & h17 & h28 & h29 & h30 & h31 & m10 & -> & MU10 & WM10 & MI10 & ST10 & SC10).
      rewrite (ret_pc_even (addr! (AddrUS.f_dsl_serialize + 0x438))) by (cbn; lia).
      unfold scells in SC10.
      assert (FR10 : rw_cells psegsUS m10 (sp + -64) _) by (eapply rw_cells_transport; [exact FR9| exact MU10| exact WM10| djg]).
      assert (MUa10 : munch [(sp - 112, sp); (A, A + 20)] m m10) by acc MUa9 MU10 WMa9 WM10.
      assert (WMa10 : wmono psegsUS m m10) by (eapply wmono_trans; eassumption).
      clear FR9 ST9 MUa9 WMa9 MU10 WM10 SC9 MI9.
       
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      release_frame FR10 ST10 sp. zstep.
      apply evt_done. unfold dsl_ser_gz_postSU. do 15 eexists.
      split; [reflexivity|]. split; [exact MUa10|]. split; [exact WMa10|]. split; [exact MI10|]. split; [exact ST10|].
      unfold scells, gz_errS. rewrite GM.
      pose proof TC as (_ & _ & _ & SPA & _).
      assert (R1 : - 2 ^ 31 <= gzeof_val p mode past < 2 ^ 31)
        by (unfold gzeof_val; repeat match goal with |- context [if ?b then _ else _] => destruct b end; first [exact SPA | lia]).
      rewrite <- (gz_stream_eq s n (gzeof_val p mode past) (gztell_val p mode past pos skip) 0 _ R1 ltac:(lia)). exact SC10.
  Qed.

  Lemma dsl_ser_gz_specSU : forall (sp lo A n p mode past pos skip err msg : Z) (s : list Z) (str slack : list byte) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsUS m -> stk psegsUS m lo sp -> lo + 112 <= sp -> sp mod 16 = 0 -> bv_unsigned x1 mod 2 = 0 ->
    A mod 8 = 0 -> 0 < A -> A + 24 <= 2^64 -> sp <= A ->
    scells m A s ->
    gztell_cells psegsUS m p mode past pos skip -> gzerror_cells psegsUS m p mode err msg -> GzHandleSU.gz_ptrU p ->
    pos + skip <= GzBoundS.GZ_OFF_MAX -> - 2 ^ 63 < pos + skip -> p + 248 <= lo ->
    (let r := gzerror_ret AddrUS.a_gzerror_1 AddrUS.a_gzerror_2 p mode err msg in
     r <> 0 -> bytes_at psegsUS m r (str ++ Z_to_bv 8 0 :: slack) /\ ~ In (Z_to_bv 8 0) str
               /\ ((- (r + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length slack))
               /\ r + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= lo) ->
    evt psegsUS (dsl_ser_gz_postSU x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc x1 sp lo A s n p mode past pos skip err msg str m)
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 5) (Z_to_bv 64 p) (Z_to_bv 64 n) (Z_to_bv 64 A)
               x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 SU_SER_GZ) fc None m (seg_rom psegsUS)).
  Proof using GZEOF GZTELL GZERR.
    intros until x31. intros MI ST LO AL RA A8 A0 AB ASP SC TC EC GP PB1 PB2 PLO STRP.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
    unfold scells in SC.
    pose proof (munch_refl [(sp - 112, sp); (A, A + 20)] m) as MU.
    pose proof (wmono_refl psegsUS m) as WM.
    unfold SU_SER_GZ.
     
    zstep. carve_frame 64%nat ST. zstep. zstep. zstep. zstep. zstep.
     
    zstep. zstep. zstep. zstep.
    br_f Br. try clear Br.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ (sp + -64) [C4 _; CB 12 _] _) FR) as [_ BT].
    pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [C1 _] _) BT) as [BT1 _]. clear BT.
    apply rw_cells_bytes_at in BT1. cbn [cells_size csize cells_bytes cbytes app Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in BT1.
    replace (sp + -64 + 16) with (sp + -48) in BT1 by lia.
    eapply evt_cut.
    { eapply (dsl_ser_bytes_spec A (sp + -48) 1 s _ _ F fc); [exact A8| exact A0| exact AB| exact BT1| lia| reflexivity| lia| exact MI| exact SC]. }
    intros ms1 PO1. destruct PO1 as (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & m1 & -> & MU1 & WM1 & MI1 & SC1).
    rewrite (ret_pc_even (addr! (AddrUS.f_dsl_serialize + 0x3ac))) by (cbn; lia).
    unfold scells in SC1.
    match goal with H : rw_cells psegsUS ?mx (sp + -64) _ |- _ => rename H into FRp end.
    match goal with H : stk psegsUS ?mx lo (sp + -64) |- _ => rename H into STp end.
    match goal with H : munch _ m ?mx |- _ => rename H into MUp end.
    match goal with H : wmono psegsUS m ?mx |- _ => rename H into WMp end.
    assert (FR1 : rw_cells psegsUS m1 (sp + -64) _) by (eapply rw_cells_transport; [exact FRp| exact MU1| exact WM1| djg]).
    assert (ST1 : stk psegsUS m1 lo (sp + -64)) by (eapply stk_transport_disjoint; [exact STp| exact MU1| exact WM1| djg]).
    assert (MUa1 : munch [(sp - 112, sp); (A, A + 20)] m m1) by acc MUp MU1 WMp WM1.
    assert (WMa1 : wmono psegsUS m m1) by (eapply wmono_trans; eassumption).
    clear FRp STp MUp WMp MU1 WM1 BT1 SC MI.
     
    zstep. zstep. zstep.
    eapply evt_cut.
    { eapply (dsl_ser_u32_spec (sp + -64) lo A _ _ m1 F fc); [exact MI1| exact ST1| lia| clear - AL; Z.div_mod_to_equations; lia| vm_compute; reflexivity
                                                            | exact A8| exact A0| exact AB| right; lia| exact SC1]. }
    intros ms2 PO2. destruct PO2 as (z5 & z6 & z7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & m2 & -> & MU2 & WM2 & MI2 & ST2 & SC2).
    rewrite (ret_pc_even (addr! (AddrUS.f_dsl_serialize + 0x3b8))) by (cbn; lia).
    unfold scells in SC2.
    assert (FR2 : rw_cells psegsUS m2 (sp + -64) _) by (eapply rw_cells_transport; [exact FR1| exact MU2| exact WM2| djg]).
    assert (MUa2 : munch [(sp - 112, sp); (A, A + 20)] m m2) by acc MUa1 MU2 WMa1 WM2.
    assert (WMa2 : wmono psegsUS m m2) by (eapply wmono_trans; eassumption).
    clear FR1 ST1 MUa1 WMa1 MU2 WM2 SC1 MI1.
     
    zstep. zstep.
    destruct (gzq_cells_munch _ m m2 _ _ _ _ _ _ _ TC EC MUa2 WMa2 ltac:(djg)) as [TC2 EC2].
    eapply GZEOF; [exact MI2| right; split; [eapply gzeof_of_tell; exact TC2| exact GP]|]. intros e11 e12.
    rewrite (ret_pc_even (addr! (AddrUS.f_dsl_serialize + 0x3c0))) by (cbn; lia).
     
    zstep. zstep. zstep. zstep.
    eapply evt_cut.
    { eapply (dsl_ser_u32_spec (sp + -64) lo A _ _ m2 F fc); [exact MI2| exact ST2| lia| clear - AL; Z.div_mod_to_equations; lia| vm_compute; reflexivity
                                                            | exact A8| exact A0| exact AB| right; lia| exact SC2]. }
    intros ms3 PO3. destruct PO3 as (w5 & w6 & w7 & w11 & w12 & w13 & w14 & w15 & w16 & w17 & m3 & -> & MU3 & WM3 & MI3 & ST3 & SC3).
    rewrite (ret_pc_even (addr! (AddrUS.f_dsl_serialize + 0x3d0))) by (cbn; lia).
    unfold scells in SC3.
    assert (FR3 : rw_cells psegsUS m3 (sp + -64) _) by (eapply rw_cells_transport; [exact FR2| exact MU3| exact WM3| djg]).
    assert (MUa3 : munch [(sp - 112, sp); (A, A + 20)] m m3) by acc MUa2 MU3 WMa2 WM3.
    assert (WMa3 : wmono psegsUS m m3) by (eapply wmono_trans; eassumption).
    clear FR2 ST2 MUa2 WMa2 MU3 WM3 SC2 MI2 TC2 EC2.
     
    zstep. zstep. zstep.
    eapply evt_cut.
    { eapply (dsl_ser_u32_spec (sp + -64) lo A _ _ m3 F fc); [exact MI3| exact ST3| lia| clear - AL; Z.div_mod_to_equations; lia| vm_compute; reflexivity
                                                            | exact A8| exact A0| exact AB| right; lia| exact SC3]. }
    intros ms4 PO4. destruct PO4 as (v5 & v6 & v7 & v11 & v12 & v13 & v14 & v15 & v16 & v17 & m4 & -> & MU4 & WM4 & MI4 & ST4 & SC4).
    rewrite (ret_pc_even (addr! (AddrUS.f_dsl_serialize + 0x3dc))) by (cbn; lia).
    unfold scells in SC4.
    assert (FR4 : rw_cells psegsUS m4 (sp + -64) _) by (eapply rw_cells_transport; [exact FR3| exact MU4| exact WM4| djg]).
    assert (MUa4 : munch [(sp - 112, sp); (A, A + 20)] m m4) by acc MUa3 MU4 WMa3 WM4.
    assert (WMa4 : wmono psegsUS m m4) by (eapply wmono_trans; eassumption).
    clear FR3 ST3 MUa3 WMa3 MU4 WM4 SC3 MI3.
     
    zstep. zstep.
    destruct (gzq_cells_munch _ m m4 _ _ _ _ _ _ _ TC EC MUa4 WMa4 ltac:(djg)) as [TC4 EC4].
    eapply GZTELL; [exact MI4| right; split; [exact TC4| split; [exact GP| split; [exact PB1| exact PB2]]]|]. intros t11 t12 t13.
    rewrite (ret_pc_even (addr! (AddrUS.f_dsl_serialize + 0x3e4))) by (cbn; lia).
     
    zstep. zstep. zstep. zstep.
    eapply evt_cut.
    { eapply (dsl_ser_u32_spec (sp + -64) lo A _ _ m4 F fc); [exact MI4| exact ST4| lia| clear - AL; Z.div_mod_to_equations; lia| vm_compute; reflexivity
                                                            | exact A8| exact A0| exact AB| right; lia| exact SC4]. }
    intros ms5 PO5. destruct PO5 as (u5 & u6 & u7 & u11 & u12 & u13 & u14 & u15 & u16 & u17 & m5 & -> & MU5 & WM5 & MI5 & ST5 & SC5).
    rewrite (ret_pc_even (addr! (AddrUS.f_dsl_serialize + 0x3f4))) by (cbn; lia).
    unfold scells in SC5.
    assert (FR5 : rw_cells psegsUS m5 (sp + -64) _) by (eapply rw_cells_transport; [exact FR4| exact MU5| exact WM5| djg]).
    assert (MUa5 : munch [(sp - 112, sp); (A, A + 20)] m m5) by acc MUa4 MU5 WMa4 WM5.
    assert (WMa5 : wmono psegsUS m m5) by (eapply wmono_trans; eassumption).
    clear FR4 ST4 MUa4 WMa4 MU5 WM5 SC4 MI4 TC4 EC4.
     
    zstep. zstep. zstep.
    eapply evt_cut.
    { eapply (dsl_ser_u32_spec (sp + -64) lo A _ _ m5 F fc); [exact MI5| exact ST5| lia| clear - AL; Z.div_mod_to_equations; lia| vm_compute; reflexivity
                                                            | exact A8| exact A0| exact AB| right; lia| exact SC5]. }
    intros ms6 PO6. destruct PO6 as (q5 & q6 & q7 & q11 & q12 & q13 & q14 & q15 & q16 & q17 & m6 & -> & MU6 & WM6 & MI6 & ST6 & SC6).
    rewrite (ret_pc_even (addr! (AddrUS.f_dsl_serialize + 0x400))) by (cbn; lia).
    unfold scells in SC6.
    assert (FR6 : rw_cells psegsUS m6 (sp + -64) _) by (eapply rw_cells_transport; [exact FR5| exact MU6| exact WM6| djg]).
    assert (MUa6 : munch [(sp - 112, sp); (A, A + 20)] m m6) by acc MUa5 MU6 WMa5 WM6.
    assert (WMa6 : wmono psegsUS m m6) by (eapply wmono_trans; eassumption).
    clear FR5 ST5 MUa5 WMa5 MU6 WM6 SC5 MI5.
     
    zstep. zstep. zstep.
    destruct (gzq_cells_munch _ m m6 _ _ _ _ _ _ _ TC EC MUa6 WMa6 ltac:(djg)) as [TC6 EC6].
    pose proof EC6 as (EP0 & _ & _ & _ & EMR & _).
    pose proof (proj1 (Startup_kit.rw_cells_app psegsUS m6 (sp + -64) [C4 (Z_to_bv 64 0)] _) FR6) as [E0 FRrest].
    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in FRrest. replace (sp + -64 + 4) with (sp + -60) in FRrest by lia.
    exact (ser_gz_tailSU sp lo A n p mode past pos skip err msg s str slack m F fc x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 LO AL RA A8 A0 AB ASP TC EC GP PB1 PB2 PLO STRP LO0 SPR junk q5 q6 q7 q12 q13 q14 q15 q16 q17 m6 MI6 ST6 SC6 FR6 MUa6 WMa6 TC6 EC6 EP0 EMR E0 FRrest).
  Qed.
End KG.
