(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslLemmas.
Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr InitMem SysStep RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres P_zmisc P_seru32 P_serstr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ser_rawz_raw_S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_serkKT.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzqStmtPS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

Local Lemma fnv_step_rangeG : forall h b, 0 <= fnv_step h b < 2^64.
Proof. intros h b. rewrite fnv_step_spec. unfold two64. apply Z.mod_pos_bound. lia. Qed.
Local Lemma fnv_fold_rangeG : forall l h, 0 <= h < 2^64 -> 0 <= fnv_fold h l < 2^64.
Proof. induction l as [|b l IH]; intros h Hh; [exact Hh|]. cbn [fnv_fold fold_left]. apply IH. apply fnv_step_rangeG. Qed.
Local Lemma fnv64_rangeG : forall l, 0 <= fnv64 l < 2^64.
Proof. intros l. unfold fnv64. apply fnv_fold_rangeG. unfold fnv_basis. lia. Qed.

 
Definition gz_errS (mode err : Z) : Z := if gz_mode_ok mode then err else 0.

 
Definition gz_msgS (p mode err msg : Z) (str : list byte) : option (list Z) :=
  if gzerror_ret AddrPS.a_gzerror_1 AddrPS.a_gzerror_2 p mode err msg =? 0 then None else Some (map bv_unsigned str).

Definition dsl_ser_gz_postS (x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (sp lo A : Z) (s : list Z) (n p mode past pos skip err msg : Z) (str : list byte)
    (m : mem) : machine_state -> Prop :=
  fun ms' => exists (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (m' : mem),
    ms' = MS (mkR ra (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc ra) fc None m' (seg_rom psegsS)
    /\ munch [(sp - 112, sp); (A, A + 20)] m m'
    /\ wmono psegsS m m' /\ mem_inv psegsS m' /\ stk psegsS m' lo sp
    /\ pscellsS m' A (s ++ ser_tag 71 ++ ser_u32 n ++ ser_i64 (gzeof_val p mode past) ++ ser_i64 (gztell_val p mode past pos skip)
                      ++ ser_i64 (gz_errS mode err) ++ ser_str (gz_msgS p mode err msg str)).

 
Lemma gzeof_of_tellG : forall (m : mem) p mode past pos skip, gztell_cells psegsS m p mode past pos skip -> gzeof_cells psegsS m p mode past.
Proof. intros m p mode past pos skip (P0 & P1 & M & PA & _ & _ & _ & CM & CP & _). unfold gzeof_cells. tauto. Qed.

Local Lemma disjoint_from_subGZ : forall W a n a' n', disjoint_from W a n -> a <= a' -> a' + n' <= a + n -> disjoint_from W a' n'.
Proof. induction W as [|[l h] W IH]; cbn; intros a n a' n' D H1 H2; [exact I|]. destruct D as [D1 D2]. split; [lia| eapply IH; eauto]. Qed.

 
Lemma gzq_cells_munchG : forall W (m m' : mem) p mode past pos skip err msg,
  gztell_cells psegsS m p mode past pos skip -> gzerror_cells psegsS m p mode err msg -> munch W m m' -> wmono psegsS m m' ->
  disjoint_from W p 248 -> gztell_cells psegsS m' p mode past pos skip /\ gzerror_cells psegsS m' p mode err msg.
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

 
Lemma gz_str_munchG : forall W lo (m m' : mem) r (str slack : list byte),
  (r <> 0 -> bytes_at psegsS m r (str ++ Z_to_bv 8 0 :: slack) /\ ~ In (Z_to_bv 8 0) str
             /\ ((- (r + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length slack))
             /\ r + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= lo) ->
  munch W m m' -> Forall (fun iv : Z * Z => lo <= fst iv) W ->
  (r <> 0 -> bytes_at psegsS m' r (str ++ Z_to_bv 8 0 :: slack) /\ ~ In (Z_to_bv 8 0) str
             /\ ((- (r + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length slack))
             /\ r + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= lo).
Proof.
  intros W lo m m' r str slack H MU FW R0. destruct (H R0) as (B & N & A & L). split; [| tauto].
  eapply bytes_at_transport; [exact B| exact MU|]. rewrite length_app. cbn [length].
  eapply disj_belowGZ; [exact FW| lia].
Qed.

 
Lemma gzerror_ret_rangeG : forall p mode err msg, 0 <= msg < 2 ^ 64 ->
  0 <= gzerror_ret AddrPS.a_gzerror_1 AddrPS.a_gzerror_2 p mode err msg < 2 ^ 64.
Proof.
  intros p mode err msg R. unfold gzerror_ret.
  destruct (p =? 0); [lia|]. destruct (negb (gz_mode_ok mode)); [lia|]. destruct (err =? -4); [lia|]. destruct (msg =? 0); lia.
Qed.

 
Local Lemma gz_byte_mod32 : forall a j, 0 <= j -> j + 8 <= 32 -> (a / 2^j) mod 2^8 = ((a mod 2^32) / 2^j) mod 2^8.
Proof.
  intros a j Hj Hj8. apply Z.bits_inj'. intros k Hk. destruct (Z_lt_dec k 8) as [L|G].
  - rewrite !Z.mod_pow2_bits_low by lia. rewrite !Z.div_pow2_bits by lia. rewrite Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Local Lemma ser_u32_modG : forall a b, a mod 2^32 = b mod 2^32 -> ser_u32 a = ser_u32 b.
Proof.
  intros a b H. unfold ser_u32. cbn [le_bytes]. rewrite !Z.div_div by lia.
  f_equal; [| f_equal; [| f_equal; [| f_equal]]].
  - rewrite (Znumtheory.Zmod_div_mod 256 (2^32) a), (Znumtheory.Zmod_div_mod 256 (2^32) b), H by (try lia; exists 16777216; reflexivity).
    reflexivity.
  - change (a / 256 mod 256) with (a / 2^8 mod 2^8). change (b / 256 mod 256) with (b / 2^8 mod 2^8).
    rewrite (gz_byte_mod32 a 8), (gz_byte_mod32 b 8), H by lia. reflexivity.
  - change (a / (256 * 256) mod 256) with (a / 2^16 mod 2^8). change (b / (256 * 256) mod 256) with (b / 2^16 mod 2^8).
    rewrite (gz_byte_mod32 a 16), (gz_byte_mod32 b 16), H by lia. reflexivity.
  - change (a / (256 * 256 * 256) mod 256) with (a / 2^24 mod 2^8). change (b / (256 * 256 * 256) mod 256) with (b / 2^24 mod 2^8).
    rewrite (gz_byte_mod32 a 24), (gz_byte_mod32 b 24), H by lia. reflexivity.
Qed.

Local Lemma ser_u32_swrapG : forall x, ser_u32 (bv_swrap 32 x) = ser_u32 x.
Proof.
  intros x. apply ser_u32_modG. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32 `div` 2) with 2147483648. change (2 ^ Z.of_N 32) with 4294967296. change (2^32) with 4294967296.
  Z.div_mod_to_equations. lia.
Qed.

Lemma gz_m64_modG : forall x, m64 x = x mod 2 ^ 64.
Proof. intros x. unfold m64. replace ones64 with (Z.ones 64) by reflexivity. apply Z.land_ones. lia. Qed.

Lemma gz_le_bytes_appG : forall a b u, le_bytes (a + b) u = le_bytes a u ++ le_bytes b (u / 256 ^ Z.of_nat a).
Proof.
  induction a as [|a IH]; intros b u.
  - cbn [Nat.add le_bytes app]. change (256 ^ Z.of_nat 0) with 1. rewrite Z.div_1_r. reflexivity.
  - cbn [Nat.add le_bytes app]. rewrite IH. f_equal. f_equal. f_equal.
    rewrite Z.div_div; [| lia| apply Z.pow_pos_nonneg; lia]. f_equal.
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity.
Qed.

Lemma gz_le8_splitG : forall u, le_bytes 8 u = le_bytes 4 u ++ le_bytes 4 (u / 2 ^ 32).
Proof. intros u. change 8%nat with (4 + 4)%nat. rewrite gz_le_bytes_appG. change (256 ^ Z.of_nat 4) with (2 ^ 32). reflexivity. Qed.

 
Lemma gz_u32_loG : forall v, ser_u32 (bv_swrap 32 (Z.land v 18446744073709551615 + 0)) = le_bytes 4 (m64 v).
Proof.
  intros v. change (le_bytes 4 (m64 v)) with (ser_u32 (m64 v)). apply ser_u32_modG. rewrite gz_m64_modG, Z.add_0_r.
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 / 2) with 2147483648. change (2 ^ 32) with 4294967296.
  change (2 ^ 64) with 18446744073709551616. Z.div_mod_to_equations; lia.
Qed.

Lemma gz_u32_hiG : forall v, ser_u32 (Z.shiftr (bv_signed (Z_to_bv 64 v)) 32) = le_bytes 4 (m64 v / 2 ^ 32).
Proof.
  intros v. change (le_bytes 4 (m64 v / 2 ^ 32)) with (ser_u32 (m64 v / 2 ^ 32)). apply ser_u32_modG. rewrite gz_m64_modG.
  rewrite Z.shiftr_div_pow2 by lia. unfold bv_signed. rewrite Z_to_bv_unsigned. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (18446744073709551616 / 2) with 9223372036854775808.
  change (2 ^ 32) with 4294967296. change (2 ^ 64) with 18446744073709551616. Z.div_mod_to_equations; lia.
Qed.

 
Lemma gz_i64_s32G : forall v, - 2 ^ 31 <= v < 2 ^ 31 -> ser_i64 v = ser_u32 v ++ ser_u32 (Z.shiftr (bv_signed (Z_to_bv 64 v)) 31).
Proof.
  intros v R. unfold ser_i64. rewrite gz_le8_splitG. f_equal.
  - change (le_bytes 4 (m64 v)) with (ser_u32 (m64 v)). apply ser_u32_modG. rewrite gz_m64_modG. change (2 ^ 64) with 18446744073709551616.
    change (2 ^ 32) with 4294967296. Z.div_mod_to_equations; lia.
  - change (le_bytes 4 (m64 v / 2 ^ 32)) with (ser_u32 (m64 v / 2 ^ 32)). apply ser_u32_modG. rewrite gz_m64_modG.
    rewrite Z.shiftr_div_pow2 by lia. unfold bv_signed. rewrite Z_to_bv_unsigned. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
    change (2 ^ Z.of_N 64) with 18446744073709551616. change (18446744073709551616 / 2) with 9223372036854775808.
    change (2 ^ 31) with 2147483648 in *. change (2 ^ 32) with 4294967296. change (2 ^ 64) with 18446744073709551616.
    Z.div_mod_to_equations; lia.
Qed.

 
Lemma gz_i64_lwG : forall e, - 2 ^ 31 <= e < 2 ^ 31 ->
  ser_i64 e = ser_u32 (bv_swrap 32 (bv_unsigned (Z_to_bv 64 e))) ++ ser_u32 (Z.shiftr (bv_signed (sx32 (Z_to_bv 64 e))) 31).
Proof.
  intros e R. rewrite (gz_i64_s32G e R). f_equal.
  - apply ser_u32_modG. rewrite Z_to_bv_unsigned. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
    change (2 ^ Z.of_N 32) with 4294967296. change (2 ^ Z.of_N 64) with 18446744073709551616. change (4294967296 / 2) with 2147483648.
    change (2 ^ 32) with 4294967296. change (2 ^ 31) with 2147483648 in *. Z.div_mod_to_equations; lia.
  - unfold sx32. rewrite Z_to_bv_unsigned. replace (bv_swrap 32 (bv_wrap 64 e)) with e; [reflexivity|].
    unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
    change (2 ^ Z.of_N 32) with 4294967296. change (2 ^ Z.of_N 64) with 18446744073709551616. change (4294967296 / 2) with 2147483648.
    change (2 ^ 31) with 2147483648 in *. Z.div_mod_to_equations; lia.
Qed.

 
Lemma gz_stream_eqG : forall s n eof tell rest, - 2 ^ 31 <= eof < 2 ^ 31 ->
  ((((((s ++ [71]) ++ ser_u32 (bv_swrap 32 (Z.land n 18446744073709551615 + 0))) ++ ser_u32 eof)
       ++ ser_u32 (Z.shiftr (bv_signed (Z_to_bv 64 eof)) 31)) ++ ser_u32 (bv_swrap 32 (Z.land tell 18446744073709551615 + 0)))
     ++ ser_u32 (Z.shiftr (bv_signed (Z_to_bv 64 tell)) 32)) ++ rest
  = s ++ ser_tag 71 ++ ser_u32 n ++ ser_i64 eof ++ ser_i64 tell ++ rest.
Proof.
  intros s n eof tell rest R1.
  assert (Hn : ser_u32 (bv_swrap 32 (Z.land n 18446744073709551615 + 0)) = ser_u32 n).
  { rewrite ser_u32_swrapG, Z.add_0_r. apply ser_u32_modG. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
    change (2 ^ 64) with 18446744073709551616. change (2 ^ 32) with 4294967296. Z.div_mod_to_equations; lia. }
  assert (Ht : ser_i64 tell = ser_u32 (bv_swrap 32 (Z.land tell 18446744073709551615 + 0)) ++ ser_u32 (Z.shiftr (bv_signed (Z_to_bv 64 tell)) 32))
    by (unfold ser_i64; rewrite gz_le8_splitG, gz_u32_loG, gz_u32_hiG; reflexivity).
  rewrite Hn, Ht, (gz_i64_s32G eof R1).
  unfold ser_tag, ser_u8. change (71 mod 256) with 71.
  rewrite <- !app_assoc. reflexivity.
Qed.

 
Local Lemma unsigned_litG : forall z, 0 <= z < 2^64 -> bv_unsigned (Z_to_bv 64 z) = z.
Proof. intros z H. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. apply Z.mod_small. exact H. Qed.

 
Local Ltac dj :=
  lazymatch goal with |- disjoint_from _ _ (Z.of_nat ?k) => let v := eval vm_compute in (Z.of_nat k) in change (Z.of_nat k) with v | _ => idtac end;
  cbn [disjoint_from app]; repeat rewrite unsigned_litG by lia; lia.

 
Local Ltac mtr MUa MUb :=
  eapply munch_trans; [exact MUa| eapply munch_weaken; [| exact MUb]]; unfold sub_fp; cbn [outside app];
  let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; repeat split; try exact I; lia.
Local Ltac mtr2 MUa MUb :=
  eapply munch_trans; [eapply munch_weaken; [| exact MUa]; unfold sub_fp; cbn [outside app];
                       let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; repeat split; try exact I; lia| exact MUb].



Lemma pgz_tagG : forall (Q : machine_state -> Prop) (A SP : Z) (s : list Z) (j16 : list byte) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  A mod 8 = 0 -> 0 < A -> A + 24 <= 2^64 -> mem_inv psegsS m -> pscellsS m A s ->
  0 <= SP -> SP + 16 <= 2^64 -> rw_cells psegsS m SP [CB 16 j16] -> (SP + 16 <= A \/ A + 20 <= SP) ->
  (forall (m' : mem) (y10 y11 y13 : word) (j12 : list byte), munch [(SP, SP + 16); (A, A + 20)] m m' -> wmono psegsS m m' ->
     mem_inv psegsS m' -> rw_cells psegsS m' SP [C4 (Z_to_bv 64 0); CB 12 j12] -> pscellsS m' A (s ++ [71]) ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 A) x9 y10 y11 x12 y13 x14 x15 x16 x17 x18
                          x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 (addr! (AddrPS.f_dsl_serialize + 0x57c))) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 A) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
                       x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 (addr! (AddrPS.f_dsl_serialize + 0x154))) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros A8 A0 AB MI SC SP0 SPB FR AP K. unfold pscellsS in SC.
  assert (ACL : 0 <= zlength (firstn (Z.to_nat 4194304) s) <= 4194304) by (unfold zlength; rewrite length_firstn; lia).
  pose proof (fnv64_rangeG (firstn (Z.to_nat 4194304) s)) as RH.
  destruct (exist (fun a => a = firstn (Z.to_nat 4194304) s) _ eq_refl) as [acc EACC]. rewrite <- EACC in SC, ACL, RH.
  pose proof (munch_refl [(SP, SP + 16); (A, A + 20)] m) as MU0. pose proof (wmono_refl psegsS m) as WM0.
  zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec (zlength acc) 4194304) as [CEQ|CL].
  - br_f_by B1 sh22. try clear B1.
    zstep. zstep. zstep.
    eapply K; [exact MU0| exact WM0| exact MI| eassumption| pbyte_cap s acc 71 EACC].
  - br_t_by B1 sh22. try clear B1.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply K; [exact MU0| exact WM0| exact MI| eassumption| pbyte_fold s acc 71 EACC ltac:(reflexivity)].
Qed.

 
Lemma pgz_e : forall (Q : machine_state -> Prop) (sp lo A p mode err msg ev : Z) (s6 : list Z) (str slack j12 : list byte) (m : mem)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
    (y5 y6 y7 g11 g12 g13 y14 y15 y16 y17 y18 y19 y20 y28 y29 y30 y31 : word),
  0 <= lo -> lo + 112 <= sp -> sp <= 2^64 -> sp mod 16 = 0 ->
  A mod 8 = 0 -> 0 < A -> A + 24 <= 2^64 -> sp <= A ->
  mem_inv psegsS m -> stk psegsS m lo (sp + -64) -> pscellsS m A s6 ->
  rw_cells psegsS m (sp + -64) [C4 (Z_to_bv 64 ev)] -> rw_cells psegsS m (sp + -60) [CB 12 j12] ->
  rw_cells psegsS m (sp + -48) [C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
  - 2 ^ 31 <= ev < 2 ^ 31 -> 0 <= msg < 2 ^ 64 ->
  (gzerror_ret AddrPS.a_gzerror_1 AddrPS.a_gzerror_2 p mode err msg <> 0 ->
   bytes_at psegsS m (gzerror_ret AddrPS.a_gzerror_1 AddrPS.a_gzerror_2 p mode err msg) (str ++ Z_to_bv 8 0 :: slack)
   /\ ~ In (Z_to_bv 8 0) str
   /\ ((- (gzerror_ret AddrPS.a_gzerror_1 AddrPS.a_gzerror_2 p mode err msg + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length slack))
   /\ gzerror_ret AddrPS.a_gzerror_1 AddrPS.a_gzerror_2 p mode err msg + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= lo) ->
  (forall (m' : mem) (z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
     munch [(sp - 112, sp); (A, A + 20)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> stk psegsS m' lo sp ->
     pscellsS m' A (s6 ++ ser_i64 ev ++ ser_str (gz_msgS p mode err msg str)) ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 z5 z6 z7 x8 x9 (Z_to_bv 64 0) z11 z12 z13 z14 z15 z16 z17 x18 x19 x20
                          x21 x22 x23 x24 x25 x26 x27 z28 z29 z30 z31) F (ret_pc x1) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_dsl_serialize + 0x5dc))) (Z_to_bv 64 (sp + -64)) x3 x4 y5 y6 y7
                       (Z_to_bv 64 A) (Z_to_bv 64 p) (Z_to_bv 64 (gzerror_ret AddrPS.a_gzerror_1 AddrPS.a_gzerror_2 p mode err msg))
                       g11 g12 g13 y14 y15 y16 y17 y18 y19 y20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                   F (Z_to_bv 64 (addr! (AddrPS.f_dsl_serialize + 0x5dc))) fc None m (seg_rom psegsS)).
Proof.
  intros until y31. intros LO0 LO SPB AL A8 A0 AB ASP MI ST SC E FRj FRs ER EMR STRP K.
  pose proof (munch_refl [(sp - 112, sp); (A, A + 20)] m) as MU0. pose proof (wmono_refl psegsS m) as WM0.
   
  zstep. zstep. zstep. zstep. zstep.
  eapply evt_cut.
  { eapply (p_dsl_ser_u32_spec (sp + -64) lo A _ _ m F fc); [exact MI| exact ST| lia| clear - AL; Z.div_mod_to_equations; lia
                                                          | vm_compute; reflexivity| exact A8| exact A0| exact AB| right; lia| exact SC]. }
  intros ms1 PO1. destruct PO1 as (k5 & k6 & k7 & k11 & k12 & k13 & k14 & k15 & k16 & k17 & m1 & -> & MU1 & WM1 & MI1 & ST1 & SC1).
  rewrite (ret_pc_even (addr! (AddrPS.f_dsl_serialize + 0x5f0))) by (cbn; lia).
  assert (E1 : rw_cells psegsS m1 (sp + -64) [C4 (Z_to_bv 64 ev)]) by (eapply rw_cells_transport; [exact E| exact MU1| exact WM1| dj]).
  assert (FRj1 : rw_cells psegsS m1 (sp + -60) [CB 12 j12]) by (eapply rw_cells_transport; [exact FRj| exact MU1| exact WM1| dj]).
  assert (FRs1 : rw_cells psegsS m1 (sp + -48) [C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1])
    by (eapply rw_cells_transport; [exact FRs| exact MU1| exact WM1| dj]).
  assert (MUa1 : munch [(sp - 112, sp); (A, A + 20)] m m1) by mtr MU0 MU1.
  assert (WMa1 : wmono psegsS m m1) by (eapply wmono_trans; [exact WM0| exact WM1]).
  clear E FRj FRs MU0 WM0 MU1 WM1 SC MI ST.
   
  zstep. zstep. zstep.
  eapply evt_cut.
  { eapply (p_dsl_ser_u32_spec (sp + -64) lo A _ _ m1 F fc); [exact MI1| exact ST1| lia| clear - AL; Z.div_mod_to_equations; lia
                                                           | vm_compute; reflexivity| exact A8| exact A0| exact AB| right; lia| exact SC1]. }
  intros ms2 PO2. destruct PO2 as (j5 & j6 & j7 & j11 & j12' & j13 & j14 & j15 & j16 & j17 & m2 & -> & MU2 & WM2 & MI2 & ST2 & SC2).
  rewrite (ret_pc_even (addr! (AddrPS.f_dsl_serialize + 0x5fc))) by (cbn; lia).
  assert (E2 : rw_cells psegsS m2 (sp + -64) [C4 (Z_to_bv 64 ev)]) by (eapply rw_cells_transport; [exact E1| exact MU2| exact WM2| dj]).
  assert (FRj2 : rw_cells psegsS m2 (sp + -60) [CB 12 j12]) by (eapply rw_cells_transport; [exact FRj1| exact MU2| exact WM2| dj]).
  assert (FRs2 : rw_cells psegsS m2 (sp + -48) [C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1])
    by (eapply rw_cells_transport; [exact FRs1| exact MU2| exact WM2| dj]).
  assert (MUa2 : munch [(sp - 112, sp); (A, A + 20)] m m2) by mtr MUa1 MU2.
  assert (WMa2 : wmono psegsS m m2) by (eapply wmono_trans; [exact WMa1| exact WM2]).
  clear E1 FRj1 FRs1 MUa1 WMa1 MU2 WM2 SC1 MI1 ST1.
   
  zstep. zstep. zstep.
  pose proof (gz_str_munchG _ lo m m2 _ str slack STRP MUa2 ltac:(repeat constructor; cbn; lia)) as STR2.
  eapply evt_cut.
  { eapply (p_dsl_ser_str_spec (sp + -64) lo A _ _ str slack m2 F fc);
      [exact MI2| exact ST2| lia| clear - AL; Z.div_mod_to_equations; lia| vm_compute; reflexivity
      | exact A8| exact A0| exact AB| right; lia| exact SC2| apply gzerror_ret_rangeG; exact EMR
      | intros R0; destruct (STR2 R0) as (B & N & AL8 & L8); split; [exact B| split; [exact N| split; [exact AL8| split; [exact L8| left; lia]]]]]. }
  intros ms3 PO3.
  destruct PO3 as (h5 & h6 & h7 & h10 & h11 & h12 & h13 & h14 & h15 & h16 & h17 & h28 & h29 & h30 & h31 & m3 & -> & MU3 & WM3 & MI3 & ST3 & SC3).
  rewrite (ret_pc_even (addr! (AddrPS.f_dsl_serialize + 0x608))) by (cbn; lia).
  assert (E3 : rw_cells psegsS m3 (sp + -64) [C4 (Z_to_bv 64 ev)]) by (eapply rw_cells_transport; [exact E2| exact MU3| exact WM3| dj]).
  assert (FRj3 : rw_cells psegsS m3 (sp + -60) [CB 12 j12]) by (eapply rw_cells_transport; [exact FRj2| exact MU3| exact WM3| dj]).
  assert (FRs3 : rw_cells psegsS m3 (sp + -48) [C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1])
    by (eapply rw_cells_transport; [exact FRs2| exact MU3| exact WM3| dj]).
  assert (MUa3 : munch [(sp - 112, sp); (A, A + 20)] m m3) by mtr MUa2 MU3.
  assert (WMa3 : wmono psegsS m m3) by (eapply wmono_trans; [exact WMa2| exact WM3]).
  clear E2 FRj2 FRs2 MUa2 WMa2 MU3 WM3 SC2 MI2 ST2 STR2 STRP.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  release_frame E3 ST3 (sp + -60).
  match goal with H : stk psegsS _ lo (sp + -60) |- _ => release_frame FRj3 H (sp + -48) end.
  match goal with H : stk psegsS _ lo (sp + -48) |- _ => release_frame FRs3 H sp end.
  zstep. zstep.
  eapply K; [exact MUa3| exact WMa3| exact MI3| eassumption|].
  unfold gz_msgS. rewrite (gz_i64_lwG ev ER). rewrite <- !app_assoc in SC3. rewrite <- !app_assoc. exact SC3.
Qed.

Section KG.
  Hypothesis GZEOF : GzqStmtPS.gzeof_stmtPS.
  Hypothesis GZTELL : GzqStmtPS.gztell_stmtPS.
  Hypothesis GZERR : GzqStmtPS.gzerror_stmtPS.

   
  Lemma pgz_tail : forall (Q : machine_state -> Prop) (sp lo A p mode err msg : Z) (s6 : list Z) (str slack j12 : list byte) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (r1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y28 y29 y30 y31 : word),
    0 <= lo -> lo + 112 <= sp -> sp <= 2^64 -> sp mod 16 = 0 ->
    A mod 8 = 0 -> 0 < A -> A + 24 <= 2^64 -> sp <= A ->
    mem_inv psegsS m -> stk psegsS m lo (sp + -64) -> pscellsS m A s6 ->
    rw_cells psegsS m (sp + -64) [C4 (Z_to_bv 64 0)] -> rw_cells psegsS m (sp + -60) [CB 12 j12] ->
    rw_cells psegsS m (sp + -48) [C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
    gzerror_cells psegsS m p mode err msg -> p + 248 <= lo ->
    (gzerror_ret AddrPS.a_gzerror_1 AddrPS.a_gzerror_2 p mode err msg <> 0 ->
     bytes_at psegsS m (gzerror_ret AddrPS.a_gzerror_1 AddrPS.a_gzerror_2 p mode err msg) (str ++ Z_to_bv 8 0 :: slack)
     /\ ~ In (Z_to_bv 8 0) str
     /\ ((- (gzerror_ret AddrPS.a_gzerror_1 AddrPS.a_gzerror_2 p mode err msg + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length slack))
     /\ gzerror_ret AddrPS.a_gzerror_1 AddrPS.a_gzerror_2 p mode err msg + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= lo) ->
    (forall (m' : mem) (z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
       munch [(sp - 112, sp); (A, A + 20)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> stk psegsS m' lo sp ->
       pscellsS m' A (s6 ++ ser_i64 (gz_errS mode err) ++ ser_str (gz_msgS p mode err msg str)) ->
       evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 z5 z6 z7 x8 x9 (Z_to_bv 64 0) z11 z12 z13 z14 z15 z16 z17 x18 x19 x20
                            x21 x22 x23 x24 x25 x26 x27 z28 z29 z30 z31) F (ret_pc x1) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR r1 (Z_to_bv 64 (sp + -64)) x3 x4 y5 y6 y7 (Z_to_bv 64 A) (Z_to_bv 64 p) y10 y11 y12 y13 y14 y15 y16 y17
                         y18 y19 y20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                     F (Z_to_bv 64 (addr! (AddrPS.f_dsl_serialize + 0x5d0))) fc None m (seg_rom psegsS)).
  Proof using GZERR.
    intros until y31. intros LO0 LO SPB AL A8 A0 AB ASP MI ST SC E0 FRj FRs EC PLO STRP K.
    pose proof EC as (EP0 & _ & _ & _ & EMR & _). pose proof EC as (_ & _ & _ & SER & _).
     
    zstep. zstep. zstep.
    destruct (gz_mode_ok mode) eqn:GM.
    -  
      eapply GZERR; [exact MI| right; exact EC
                    | right; split; [lia| split; [lia| split; [exists (Z_to_bv 64 0); exact E0| right; lia]]]
                    | intros g11 g12 g13 NS; exfalso; unfold gzerror_stores in NS; rewrite GM in NS;
                      rewrite (proj2 (Z.eqb_neq p 0)), (proj2 (Z.eqb_neq (sp + -64) 0)) in NS by lia; discriminate NS
                    | intros me g11 g12 g13 _ Ee MUe WMe MIg].
      rewrite (ret_pc_even (addr! (AddrPS.f_dsl_serialize + 0x5dc))) by (cbn; lia).
      assert (FRj1 : rw_cells psegsS me (sp + -60) [CB 12 j12]) by (eapply rw_cells_transport; [exact FRj| exact MUe| exact WMe| dj]).
      assert (FRs1 : rw_cells psegsS me (sp + -48) [C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1])
        by (eapply rw_cells_transport; [exact FRs| exact MUe| exact WMe| dj]).
      assert (ST1 : stk psegsS me lo (sp + -64)) by (eapply stk_transport_disjoint; [exact ST| exact MUe| exact WMe| dj]).
      assert (SC1 : pscellsS me A s6) by (unfold pscellsS in *; eapply rw_cells_transport; [exact SC| exact MUe| exact WMe| dj]).
      pose proof (gz_str_munchG _ lo m me _ str slack STRP MUe ltac:(repeat constructor; cbn; lia)) as STR1.
      eapply (pgz_e Q sp lo A p mode err msg err s6 str slack j12 me F fc);
        [lia| lia| lia| exact AL| exact A8| exact A0| exact AB| exact ASP| exact MIg| exact ST1| exact SC1| exact Ee| exact FRj1| exact FRs1
        | exact SER| exact EMR| exact STR1|].
      intros m' z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 MU' WM' MI' ST' SC'.
      eapply K; [mtr2 MUe MU'| eapply wmono_trans; [exact WMe| exact WM']| exact MI'| exact ST'|].
      unfold gz_errS. rewrite GM. exact SC'.
    -  
      eapply GZERR; [exact MI| right; exact EC
                    | right; split; [lia| split; [lia| split; [exists (Z_to_bv 64 0); exact E0| right; lia]]]
                    | intros g11 g12 g13 _
                    | intros me g11 g12 g13 SS; exfalso; unfold gzerror_stores in SS; rewrite GM, andb_false_r in SS; cbn in SS; discriminate SS].
      rewrite (ret_pc_even (addr! (AddrPS.f_dsl_serialize + 0x5dc))) by (cbn; lia).
      eapply (pgz_e Q sp lo A p mode err msg 0 s6 str slack j12 m F fc);
        [lia| lia| lia| exact AL| exact A8| exact A0| exact AB| exact ASP| exact MI| exact ST| exact SC| exact E0| exact FRj| exact FRs
        | lia| exact EMR| exact STRP|].
      intros m' z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 MU' WM' MI' ST' SC'.
      eapply K; [exact MU'| exact WM'| exact MI'| exact ST'|].
      unfold gz_errS. rewrite GM. exact SC'.
  Qed.

  Lemma dsl_ser_gz_specS : forall (sp lo A n p mode past pos skip err msg : Z) (s : list Z) (str slack : list byte) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsS m -> stk psegsS m lo sp -> lo + 112 <= sp -> sp mod 16 = 0 -> bv_unsigned x1 mod 2 = 0 ->
    A mod 8 = 0 -> 0 < A -> A + 24 <= 2^64 -> sp <= A ->
    pscellsS m A s ->
    gztell_cells psegsS m p mode past pos skip -> gzerror_cells psegsS m p mode err msg -> p + 248 <= lo ->
    (let r := gzerror_ret AddrPS.a_gzerror_1 AddrPS.a_gzerror_2 p mode err msg in
     r <> 0 -> bytes_at psegsS m r (str ++ Z_to_bv 8 0 :: slack) /\ ~ In (Z_to_bv 8 0) str
               /\ ((- (r + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length slack))
               /\ r + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= lo) ->
    evt psegsS (dsl_ser_gz_postS x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc x1 sp lo A s n p mode past pos skip err msg str m)
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 5) (Z_to_bv 64 p) (Z_to_bv 64 n) (Z_to_bv 64 A)
               x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S_DSL_SERIALIZE) fc None m (seg_rom psegsS)).
  Proof using GZEOF GZTELL GZERR.
    intros until x31. intros MI ST LO AL RA A8 A0 AB ASP SC TC EC PLO STRP.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
    unfold pscellsS in SC.
    pose proof (munch_refl [(sp - 112, sp); (A, A + 20)] m) as MU.
    pose proof (wmono_refl psegsS m) as WM.
    unfold S_DSL_SERIALIZE.
    zstep. carve_frame 64%nat ST. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep.
    br_f Br. try clear Br.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
     
    lazymatch goal with FR : rw_cells psegsS ?m1 (sp + -64) _ |- _ =>
      destruct (proj1 (Startup_kit.rw_cells_app psegsS m1 (sp + -64) [CB 16 _] _) FR) as [FR16 FRs]; clear FR end.
    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in FRs. replace (sp + -64 + 16) with (sp + -48) in FRs by lia.
    eapply (pgz_tagG _ A (sp + -64) s); [exact A8| exact A0| exact AB| exact MI| exact SC| lia| lia| exact FR16| left; lia|].
    intros m3 y10 y11 y13 j12 MU3 WM3 MI3 FRe SC3.
    destruct (proj1 (Startup_kit.rw_cells_app psegsS m3 (sp + -64) [C4 (Z_to_bv 64 0)] _) FRe) as [E3 FRj3]. clear FRe.
    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in FRj3. replace (sp + -64 + 4) with (sp + -60) in FRj3 by lia.
    assert (FRs3 : rw_cells psegsS m3 (sp + -48) _) by (eapply rw_cells_transport; [exact FRs| exact MU3| exact WM3| dj]).
    assert (ST3 : stk psegsS m3 lo (sp + -64)) by (eapply stk_transport_disjoint; [exact ST| exact MU3| exact WM3| dj]).
    assert (MUa3 : munch [(sp - 112, sp); (A, A + 20)] m m3) by mtr MU MU3.
    assert (WMa3 : wmono psegsS m m3) by (eapply wmono_trans; [exact WM| exact WM3]).
    clear FRs ST MU3 WM3 MU WM MI SC FR16.
     
    zstep. zstep. zstep.
    eapply evt_cut.
    { eapply (p_dsl_ser_u32_spec (sp + -64) lo A _ _ m3 F fc); [exact MI3| exact ST3| lia| clear - AL; Z.div_mod_to_equations; lia
                                                             | vm_compute; reflexivity| exact A8| exact A0| exact AB| right; lia| exact SC3]. }
    intros ms4 PO4. destruct PO4 as (z5 & z6 & z7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & m4 & -> & MU4 & WM4 & MI4 & ST4 & SC4).
    rewrite (ret_pc_even (addr! (AddrPS.f_dsl_serialize + 0x588))) by (cbn; lia).
    assert (E4 : rw_cells psegsS m4 (sp + -64) [C4 (Z_to_bv 64 0)]) by (eapply rw_cells_transport; [exact E3| exact MU4| exact WM4| dj]).
    assert (FRj4 : rw_cells psegsS m4 (sp + -60) [CB 12 j12]) by (eapply rw_cells_transport; [exact FRj3| exact MU4| exact WM4| dj]).
    assert (FRs4 : rw_cells psegsS m4 (sp + -48) _) by (eapply rw_cells_transport; [exact FRs3| exact MU4| exact WM4| dj]).
    assert (MUa4 : munch [(sp - 112, sp); (A, A + 20)] m m4) by mtr MUa3 MU4.
    assert (WMa4 : wmono psegsS m m4) by (eapply wmono_trans; [exact WMa3| exact WM4]).
    clear E3 FRj3 FRs3 ST3 MUa3 WMa3 MU4 WM4 SC3 MI3.
     
    zstep. zstep.
    destruct (gzq_cells_munchG _ m m4 _ _ _ _ _ _ _ TC EC MUa4 WMa4 ltac:(dj)) as [TC4 EC4].
    eapply GZEOF; [exact MI4| right; eapply gzeof_of_tellG; exact TC4|]. intros e11 e12.
    rewrite (ret_pc_even (addr! (AddrPS.f_dsl_serialize + 0x590))) by (cbn; lia).
    clear TC4 EC4.
     
    zstep. zstep. zstep. zstep.
    eapply evt_cut.
    { eapply (p_dsl_ser_u32_spec (sp + -64) lo A _ _ m4 F fc); [exact MI4| exact ST4| lia| clear - AL; Z.div_mod_to_equations; lia
                                                             | vm_compute; reflexivity| exact A8| exact A0| exact AB| right; lia| exact SC4]. }
    intros ms5 PO5. destruct PO5 as (w5 & w6 & w7 & w11 & w12 & w13 & w14 & w15 & w16 & w17 & m5 & -> & MU5 & WM5 & MI5 & ST5 & SC5).
    rewrite (ret_pc_even (addr! (AddrPS.f_dsl_serialize + 0x5a0))) by (cbn; lia).
    assert (E5 : rw_cells psegsS m5 (sp + -64) [C4 (Z_to_bv 64 0)]) by (eapply rw_cells_transport; [exact E4| exact MU5| exact WM5| dj]).
    assert (FRj5 : rw_cells psegsS m5 (sp + -60) [CB 12 j12]) by (eapply rw_cells_transport; [exact FRj4| exact MU5| exact WM5| dj]).
    assert (FRs5 : rw_cells psegsS m5 (sp + -48) _) by (eapply rw_cells_transport; [exact FRs4| exact MU5| exact WM5| dj]).
    assert (MUa5 : munch [(sp - 112, sp); (A, A + 20)] m m5) by mtr MUa4 MU5.
    assert (WMa5 : wmono psegsS m m5) by (eapply wmono_trans; [exact WMa4| exact WM5]).
    clear E4 FRj4 FRs4 ST4 MUa4 WMa4 MU5 WM5 SC4 MI4.
     
    zstep. zstep. zstep.
    eapply evt_cut.
    { eapply (p_dsl_ser_u32_spec (sp + -64) lo A _ _ m5 F fc); [exact MI5| exact ST5| lia| clear - AL; Z.div_mod_to_equations; lia
                                                             | vm_compute; reflexivity| exact A8| exact A0| exact AB| right; lia| exact SC5]. }
    intros ms6 PO6. destruct PO6 as (v5 & v6 & v7 & v11 & v12 & v13 & v14 & v15 & v16 & v17 & m6 & -> & MU6 & WM6 & MI6 & ST6 & SC6).
    rewrite (ret_pc_even (addr! (AddrPS.f_dsl_serialize + 0x5ac))) by (cbn; lia).
    assert (E6 : rw_cells psegsS m6 (sp + -64) [C4 (Z_to_bv 64 0)]) by (eapply rw_cells_transport; [exact E5| exact MU6| exact WM6| dj]).
    assert (FRj6 : rw_cells psegsS m6 (sp + -60) [CB 12 j12]) by (eapply rw_cells_transport; [exact FRj5| exact MU6| exact WM6| dj]).
    assert (FRs6 : rw_cells psegsS m6 (sp + -48) _) by (eapply rw_cells_transport; [exact FRs5| exact MU6| exact WM6| dj]).
    assert (MUa6 : munch [(sp - 112, sp); (A, A + 20)] m m6) by mtr MUa5 MU6.
    assert (WMa6 : wmono psegsS m m6) by (eapply wmono_trans; [exact WMa5| exact WM6]).
    clear E5 FRj5 FRs5 ST5 MUa5 WMa5 MU6 WM6 SC5 MI5.
     
    zstep. zstep.
    destruct (gzq_cells_munchG _ m m6 _ _ _ _ _ _ _ TC EC MUa6 WMa6 ltac:(dj)) as [TC6 EC6].
    eapply GZTELL; [exact MI6| right; exact TC6|]. intros t11 t12 t13.
    rewrite (ret_pc_even (addr! (AddrPS.f_dsl_serialize + 0x5b4))) by (cbn; lia).
    clear TC6 EC6.
     
    zstep. zstep. zstep. zstep.
    eapply evt_cut.
    { eapply (p_dsl_ser_u32_spec (sp + -64) lo A _ _ m6 F fc); [exact MI6| exact ST6| lia| clear - AL; Z.div_mod_to_equations; lia
                                                             | vm_compute; reflexivity| exact A8| exact A0| exact AB| right; lia| exact SC6]. }
    intros ms7 PO7. destruct PO7 as (u5 & u6 & u7 & u11 & u12 & u13 & u14 & u15 & u16 & u17 & m7 & -> & MU7 & WM7 & MI7 & ST7 & SC7).
    rewrite (ret_pc_even (addr! (AddrPS.f_dsl_serialize + 0x5c4))) by (cbn; lia).
    assert (E7 : rw_cells psegsS m7 (sp + -64) [C4 (Z_to_bv 64 0)]) by (eapply rw_cells_transport; [exact E6| exact MU7| exact WM7| dj]).
    assert (FRj7 : rw_cells psegsS m7 (sp + -60) [CB 12 j12]) by (eapply rw_cells_transport; [exact FRj6| exact MU7| exact WM7| dj]).
    assert (FRs7 : rw_cells psegsS m7 (sp + -48) _) by (eapply rw_cells_transport; [exact FRs6| exact MU7| exact WM7| dj]).
    assert (MUa7 : munch [(sp - 112, sp); (A, A + 20)] m m7) by mtr MUa6 MU7.
    assert (WMa7 : wmono psegsS m m7) by (eapply wmono_trans; [exact WMa6| exact WM7]).
    clear E6 FRj6 FRs6 ST6 MUa6 WMa6 MU7 WM7 SC6 MI6.
     
    zstep. zstep. zstep.
    eapply evt_cut.
    { eapply (p_dsl_ser_u32_spec (sp + -64) lo A _ _ m7 F fc); [exact MI7| exact ST7| lia| clear - AL; Z.div_mod_to_equations; lia
                                                             | vm_compute; reflexivity| exact A8| exact A0| exact AB| right; lia| exact SC7]. }
    intros ms8 PO8. destruct PO8 as (q5 & q6 & q7 & q11 & q12 & q13 & q14 & q15 & q16 & q17 & m8 & -> & MU8 & WM8 & MI8 & ST8 & SC8).
    rewrite (ret_pc_even (addr! (AddrPS.f_dsl_serialize + 0x5d0))) by (cbn; lia).
    assert (E8 : rw_cells psegsS m8 (sp + -64) [C4 (Z_to_bv 64 0)]) by (eapply rw_cells_transport; [exact E7| exact MU8| exact WM8| dj]).
    assert (FRj8 : rw_cells psegsS m8 (sp + -60) [CB 12 j12]) by (eapply rw_cells_transport; [exact FRj7| exact MU8| exact WM8| dj]).
    assert (FRs8 : rw_cells psegsS m8 (sp + -48) _) by (eapply rw_cells_transport; [exact FRs7| exact MU8| exact WM8| dj]).
    assert (MUa8 : munch [(sp - 112, sp); (A, A + 20)] m m8) by mtr MUa7 MU8.
    assert (WMa8 : wmono psegsS m m8) by (eapply wmono_trans; [exact WMa7| exact WM8]).
    clear E7 FRj7 FRs7 ST7 MUa7 WMa7 MU8 WM8 SC7 MI7.
     
    destruct (gzq_cells_munchG _ m m8 _ _ _ _ _ _ _ TC EC MUa8 WMa8 ltac:(dj)) as [_ EC8].
    cbv zeta in STRP.
    pose proof (gz_str_munchG _ lo m m8 _ str slack STRP MUa8 ltac:(repeat constructor; cbn; lia)) as STR8.
    pose proof TC as (_ & _ & _ & SPA & _).
    assert (R1 : - 2 ^ 31 <= gzeof_val p mode past < 2 ^ 31)
      by (unfold gzeof_val; repeat match goal with |- context [if ?b then _ else _] => destruct b end; first [exact SPA | lia]).
    eapply (pgz_tail _ sp lo A p mode err msg _ str slack j12 m8 F fc);
      [lia| lia| lia| exact AL| exact A8| exact A0| exact AB| exact ASP| exact MI8| exact ST8| exact SC8| exact E8| exact FRj8| exact FRs8
      | exact EC8| exact PLO| exact STR8|].
    intros m' w5' w6' w7' w11' w12' w13' w14' w15' w16' w17' w28' w29' w30' w31' MU' WM' MI' ST' SC'.
    apply evt_done. unfold dsl_ser_gz_postS.
    exists w5', w6', w7', w11', w12', w13', w14', w15', w16', w17', w28', w29', w30', w31', m'.
    split; [reflexivity|]. split; [eapply munch_trans; [exact MUa8| exact MU']|].
    split; [eapply wmono_trans; [exact WMa8| exact WM']|]. split; [exact MI'|]. split; [exact ST'|].
    rewrite <- (gz_stream_eqG s n (gzeof_val p mode past) (gztell_val p mode past pos skip) _ R1). exact SC'.
  Qed.
End KG.
