(*                        (api r2          PLAIN, lps         ; for       , piece stage_siteP_stmt_r2):                           = the 11-15                       with the imports retargeted (            ,        twins    , P_mut_lib =       's r2 twin         , the one copy). Proof text unchanged. No address in this text. *)
(* unit-d             the image-free names that Orig/DP/Sp/P_stage takes from P_trM27 (mmap-port's arm 27 walk,
   which has no Orig twin yet), copied verbatim from the patched                 (     tree): mod3_exprP(_eq), chb_u8,
   chpc_u8, mscan_hget_scan, opnd_of_u8_pre, mbyte, xs_eq, fillw, le1_lit, mbyte_fill_byte, fillw_fb. No address.
   An Orig P_trM27, when written, Requires this text instead of restating them. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg F_memcpy.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.   (*              the r2 frame (exports VmCells, USpTac) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_u16_u64 P_aflag PA_mut P_mut_lib.   (*              the        twins (   ); P_mut_lib =       's r2 twin         , the one copy *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** clang's "b % 3" for a loaded byte on plain (li 171 ; mul ; srli 9 ; slli 1 ; subw ; subw ; andi 255), as the stepper renders it *)
(** unit-d: a Local copy of                  's checkN / checkN_sound (the one change from the verbatim copy), so this
    text does not Require U_tr_I *)
Local Fixpoint checkNL (k : nat) (f : Z -> bool) : bool := match k with O => true | S k' => f (Z.of_nat k') && checkNL k' f end.
Local Lemma checkN_soundL : forall k f, checkNL k f = true -> forall b, 0 <= b < Z.of_nat k -> f b = true.
Proof.
  induction k as [|k IH]; intros f H b Hb; [lia|]. cbn [checkNL] in H. apply andb_prop in H. destruct H as [H1 H2].
  destruct (Z.eq_dec b (Z.of_nat k)) as [->|NE]; [exact H1|]. apply (IH f H2). lia.
Qed.

Definition mod3_exprP (b : Z) : Z :=
  Z.land (Z.land (bv_swrap 32 (Z.land (bv_swrap 32 (b - (b * 171) ≫ 9)) 18446744073709551615
                               - Z.land (((b * 171) ≫ 9) ≪ 1) 18446744073709551615)) 18446744073709551615) 255.
Lemma mod3_exprP_eq : forall b, 0 <= b < 256 -> mod3_exprP b = b mod 3.
Proof.
  intros b Hb. apply Z.eqb_eq. apply (checkN_soundL 256 (fun x => mod3_exprP x =? x mod 3)); [vm_compute; reflexivity| exact Hb].
Qed.

(** the inlined choice byte is the u8 read *)
Lemma chb_u8 : forall v P, chb v P = u8_val v P.
Proof. intros v P. unfold chb, u8_val, obyte. destruct (mv_pc v <? mv_frame_end v); reflexivity. Qed.
Lemma chpc_u8 : forall v, chpc v = u8_pc v.
Proof. intros v. unfold chpc, u8_pc. destruct (mv_pc v <? mv_frame_end v); reflexivity. Qed.

(** P_mut_lib's scan (slot numbers) vs H_hget's (entries), over V's 16 triples *)
Lemma mscan_hget_scan : forall (k : nat) (i start kind : Z) (hs : list (Z * Z * Z)), length hs = 16%nat ->
  match mscan k i start kind hs with
  | Some slot => hget_scan hs (start + i) k kind = Some (nth (Z.to_nat slot) hs hzero) /\ 0 <= slot < 16
                 /\ hkd (nth (Z.to_nat slot) hs hzero) = kind
  | None => hget_scan hs (start + i) k kind = None
  end.
Proof.
  induction k as [|k IH]; intros i start kind hs HL; cbn [mscan hget_scan]; [reflexivity|].
  set (slot := (start + i) mod 16).
  pose proof (Z.mod_pos_bound (start + i) 16 ltac:(lia)) as SR. fold slot in SR.
  rewrite (nth_error_nth' hs (Z.to_nat slot) hzero) by lia.
  destruct (nth (Z.to_nat slot) hs hzero) as [[k0 p0] n0] eqn:EN.
  unfold hkd at 1. cbn [fst].
  destruct (Z.eqb_spec k0 kind) as [EK|NK].
  - rewrite EN. split; [reflexivity|]. split; [exact SR|]. unfold hkd. cbn. exact EK.
  - specialize (IH (i + 1) start kind hs HL). replace (start + (i + 1)) with (start + i + 1) in IH by lia.
    destruct (mscan k (i + 1) start kind hs); exact IH.
Qed.

Lemma remu_lit' : forall x y, 0 <= x < 2^64 -> 0 < y < 2^64 -> mul_div M_REMU (Z_to_bv 64 x) (Z_to_bv 64 y) = Z_to_bv 64 (x mod y).
Proof.
  intros x y Hx Hy. unfold mul_div. rewrite (unsigned_lit y) by lia.
  replace (y =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  pose proof (Z.mod_pos_bound x y ltac:(lia)) as B.
  apply bv_eq. rewrite bv_modu_unsigned, !unsigned_lit by lia. reflexivity.
Qed.

Lemma opnd_of_u8_pre :forall vA v P, u8_pre vA v P -> opnd_pre vA v P.
Proof. intros vA v P (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9). split; [exact A1|]. unfold VSIZE in *. repeat split; try assumption; lia. Qed.

Definition mbyte (x' : Z) : Z := Z.shiftr (Z.land (x' * 1332534557) 18446744073709551615) 24.

Lemma xs_eq : forall x,
  Z.lxor (Z.shiftr (Z.lxor (Z.land (Z.shiftl (Z.lxor (Z.shiftr x 12) x) 25) 18446744073709551615) (Z.lxor (Z.shiftr x 12) x)) 27)
         (Z.lxor (Z.land (Z.shiftl (Z.lxor (Z.shiftr x 12) x) 25) 18446744073709551615) (Z.lxor (Z.shiftr x 12) x))
  = DslState.xorshift_next x.
Proof.
  intros x. unfold DslState.xorshift_next, DslBytes.shr64, DslBytes.shl64, DslBytes.m64. change DslBytes.ones64 with 18446744073709551615.
  rewrite (Z.lxor_comm (Z.shiftr x 12) x). set (x1 := Z.lxor x (Z.shiftr x 12)).
  rewrite (Z.lxor_comm (Z.land (Z.shiftl x1 25) _) x1). set (x2 := Z.lxor x1 _).
  rewrite (Z.lxor_comm (Z.shiftr x2 27) x2). reflexivity.
Qed.

Fixpoint fillw (k : nat) (i : Z) (x : Z) (bs : list byte) : list byte * Z :=
  match k with
  | O => (bs, x)
  | S k' => let x' := DslState.xorshift_next x in fillw k' (i + 1) x' (upd bs (Z.to_nat i) (Z_to_bv 8 (mbyte x')))
  end.

Lemma le1_lit : forall v, 0 <= v < 2^64 -> le1 (Z_to_bv 64 v) = [Z_to_bv 8 v].
Proof. intros v Hv. unfold le1. rewrite unsigned_lit by lia. reflexivity. Qed.

Lemma mbyte_fill_byte : forall x, (Z_to_bv 8 (mbyte x) : bv 8) = Z_to_bv 8 (DslState.fill_byte x).
Proof.
  intros x. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with (2 ^ 8).
  unfold mbyte, DslState.fill_byte, DslBytes.m32. change DslBytes.ones32 with (Z.ones 32). change 18446744073709551615 with (Z.ones 64). rewrite !Z.land_ones by lia.
  change DslState.rand_mult_lo with 1332534557. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
  rewrite !Z.shiftr_div_pow2 by lia.
  apply Z.bits_inj'. intros n Hn.
  destruct (Z_lt_dec n 8).
  - rewrite !Z.mod_pow2_bits_low by lia. rewrite !Z.div_pow2_bits by lia. rewrite !Z.mod_pow2_bits_low by lia.
    rewrite <- (Z.mod_pow2_bits_low (x * 1332534557) 32 (n + 24)) by lia.
    rewrite <- (Z.mod_pow2_bits_low (x mod 2 ^ 32 * 1332534557) 32 (n + 24)) by lia.
    rewrite <- Zmult_mod_idemp_l. reflexivity.
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

(** the machine's in-place fill = the model's list spliced in at [i] *)
Lemma fillw_fb : forall k i x (bs : list byte), 0 <= i -> (Z.to_nat i + k <= length bs)%nat ->
  fillw k i x bs = (firstn (Z.to_nat i) bs ++ map (Z_to_bv 8) (fb_list k x) ++ skipn (Z.to_nat i + k) bs, fb_last k x).
Proof.
  induction k as [|k IH]; intros i x bs I0 LEN; cbn [fillw fb_list fb_last].
  - cbn [map app]. rewrite Nat.add_0_r, firstn_skipn. reflexivity.
  - set (b' := Z_to_bv 8 (mbyte (DslState.xorshift_next x)) : byte).
    rewrite (IH (i + 1) (DslState.xorshift_next x) (upd bs (Z.to_nat i) b') ltac:(lia) ltac:(rewrite upd_length; lia)).
    f_equal.
    destruct (upd_app_split bs (Z.to_nat i) b' ltac:(lia)) as (pre & y & post & E & Hlen & Hupd).
    rewrite Hupd, E. replace (Z.to_nat (i + 1)) with (S (length pre)) by lia. rewrite <- Hlen.
    rewrite (firstn_app (S (length pre))), firstn_all2 by lia. replace (S (length pre) - length pre)%nat with 1%nat by lia. cbn [firstn].
    rewrite (firstn_app (length pre)). rewrite (firstn_all2 pre) by lia. rewrite Nat.sub_diag. cbn [firstn]. rewrite app_nil_r.
    rewrite (skipn_app (S (length pre) + k)), (skipn_all2 pre) by lia. replace (S (length pre) + k - length pre)%nat with (S k) by lia. cbn [skipn app].
    rewrite (skipn_app (length pre + S k)), (skipn_all2 pre) by lia. replace (length pre + S k - length pre)%nat with (S k) by lia. cbn [skipn app].
    rewrite <- app_assoc. cbn [app map]. subst b'. rewrite mbyte_fill_byte. reflexivity.
Qed.

