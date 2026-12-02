(*         P2-B: lifted to J6U/Infl6B's statement layer on P's frame and code (                   ). *)
(*         TRIAL            (ZI_INFLATE_P converter route): J6S/Infl6B carried to the dsl plain image by        's pipeline
   (tablify value mode against                      +                         ). Scratch only. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrEP.v md5                                  *)
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inftrees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateGarb.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvLoop.
From Stdlib Require Import NArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From LinuxProcessSemantics.LinuxProcessSem Require Import State.
From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From LinuxProcessSemantics.Riscv Require Import Instr.
From LinuxProcessSemantics.Riscv Require Import Decode.
From LinuxProcessSemantics.Riscv Require Import DecodeC.
From LinuxProcessSemantics.Riscv Require Import Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import CatExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import CatSim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import SeqExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import StoreOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Tac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvApi.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvCall.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflCtx6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflArmLib6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import L1SymSplitArm6p.   (*     (         ):        cut form for the walks *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflArmLib6bp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflNeed6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflArmLib6cp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflArmLib6dp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import UpdWin6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateRc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateCall.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZChecksum.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflLoop6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import Callee6ip.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import Infl6p.
Import InflLv Infl6A.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache.
Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
Definition ilL : cfg := ilSx [(addr! (AddrP.f_inflate + 0x1c1c)); (addr! (AddrP.f_inflate + 0x1ccc)); AddrP.f_crc32] [].   (* P2-B: + crc32 (gzip check) *)

(* [comment removed for export] *)
Definition lv_pins : list (Z * expr) :=
  [(2, EVar 32%nat); (8, EVar 33%nat); (10, EVar 34%nat); (11, EVar 35%nat);
   (18, EVar 36%nat); (19, EAdd (EVar 37%nat) (EVar 38%nat)); (1, EVar 39%nat); (23, EVar 40%nat); (24, EVar 41%nat);
   (27, EAdd (EVar 43%nat) (EVar 44%nat)); (9, EVar 45%nat)].

Lemma pins_of_leave : forall v s c r R,
  LREG_leave v (mkW s c r) R ->
  getr R 2 = zw (cv_sp v - 224) /\ getr R 8 = zw (cv_S v) /\ getr R 10 = zw (cv_ZP v) /\ getr R 11 = zw (cv_flush v)
  /\ getr R 18 = zw (ir_have r) /\ getr R 19 = zw (cv_P0 v + ir_put r) /\ getr R 1 = zw (ir_left r)
  /\ getr R 23 = zw (ir_hold r) /\ getr R 24 = zw (ir_bits r) /\ getr R 27 = zw (cv_I0 v + ir_next r)
  /\ getr R 9 = zw (ir_ret r) /\ getr R 3 = getr (cv_R0 v) 3 /\ getr R 4 = getr (cv_R0 v) 4.
Proof.
  intros v s c r R H. unfold LREG_leave, LVARS, INF_FRAME in H. cbn [w_r] in H.
  destruct H as (G2 & G25 & G10 & G11 & G3 & G4 & (G9 & G18 & G1 & G22 & G23 & G26) & G8).
  repeat split; assumption.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Lemma sel_flush4 : forall f, 0 <= f <= 6 -> ((f + -4) mod 2 ^ 64 <? 1) = (f =? 4).
Proof.
  intros f Hf. change (2 ^ 64) with 18446744073709551616.
  destruct (Z.eqb_spec f 4) as [->|NE]; [reflexivity|].
  apply Z.ltb_ge. lia.
Qed.
Lemma sel_ret0 : forall x, - 2 ^ 31 <= x < 2 ^ 31 -> (x mod 2 ^ 64 <? 1) = (x =? 0).
Proof.
  intros x Hx. change (2 ^ 64) with 18446744073709551616. change (2 ^ 31) with 2147483648 in Hx.
  destruct (Z.eqb_spec x 0) as [->|NE]; [reflexivity|]. apply Z.ltb_ge. lia.
Qed.
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Lemma wrap32_eqb0 : forall x, - 2 ^ 32 < x < 2 ^ 32 -> (wrap32 x =? 0) = (x =? 0).
Proof.
  intros x Hx. rewrite wrap32_mod. destruct (Z.eqb_spec x 0) as [->|NE]; [reflexivity|].
  apply Z.eqb_neq. destruct (Z_lt_le_dec x 0) as [L|L].
  - replace (x mod 2 ^ 32) with (x + 2 ^ 32) by (apply Z.mod_unique with (-1); lia). lia.
  - rewrite Z.mod_small by lia. exact NE.
Qed.
Lemma sel_inout : forall a b c d, 0 <= a -> 0 <= b -> 0 <= c -> 0 <= d ->
  (Z.lor (Z.lxor a b) (Z.lxor c d) <? 1) = ((a - b =? 0) && (c - d =? 0)).
Proof.
  intros a b c d Ha Hb Hc Hd.
  assert (X1 : 0 <= Z.lxor a b) by (apply Z.lxor_nonneg; lia).
  assert (X2 : 0 <= Z.lxor c d) by (apply Z.lxor_nonneg; lia).
  assert (X3 : 0 <= Z.lor (Z.lxor a b) (Z.lxor c d)) by (apply Z.lor_nonneg; lia).
  destruct (Z.eqb_spec (a - b) 0) as [E1|E1]; destruct (Z.eqb_spec (c - d) 0) as [E2|E2]; cbn [andb].
  - replace b with a by lia. replace d with c by lia. rewrite !Z.lxor_nilpotent. cbn. reflexivity.
  - apply Z.ltb_ge. assert (Z.lxor c d <> 0) by (intros E; apply Z.lxor_eq in E; lia).
    assert (Z.lor (Z.lxor a b) (Z.lxor c d) <> 0) by (intros E; apply Z.lor_eq_0_iff in E; lia). lia.
  - apply Z.ltb_ge. assert (Z.lxor a b <> 0) by (intros E; apply Z.lxor_eq in E; lia).
    assert (Z.lor (Z.lxor a b) (Z.lxor c d) <> 0) by (intros E; apply Z.lor_eq_0_iff in E; lia). lia.
  - apply Z.ltb_ge. assert (Z.lxor a b <> 0) by (intros E; apply Z.lxor_eq in E; lia).
    assert (Z.lor (Z.lxor a b) (Z.lxor c d) <> 0) by (intros E; apply Z.lor_eq_0_iff in E; lia). lia.
Qed.
Lemma sel01 : forall a b c : bool,
  (Z.land (Z.lor (if a then 1 else 0) (if b then 1 else 0)) (if c then 1 else 0) <> 0) <-> ((b || a) && c = true).
Proof. intros [|] [|] [|]; cbv; split; intros H; try reflexivity; try discriminate; exfalso; apply H; reflexivity. Qed.
Lemma sel01f : forall a b c : bool,
  ((b || a) && c = false) -> Z.land (Z.lor (if a then 1 else 0) (if b then 1 else 0)) (if c then 1 else 0) = 0.
Proof. intros [|] [|] [|]; cbv; intros H; try reflexivity; discriminate. Qed.

(* [comment removed for export] *)
Lemma lxor_eqb : forall a k, 0 <= a -> 0 <= k -> (Z.lxor a k <? 1) = (a =? k).
Proof.
  intros a k Ha Hk. assert (X : 0 <= Z.lxor a k) by (apply Z.lxor_nonneg; lia).
  destruct (Z.eqb_spec a k) as [->|NE].
  - rewrite Z.lxor_nilpotent. reflexivity.
  - apply Z.ltb_ge. assert (Z.lxor a k <> 0) by (intros E; apply Z.lxor_eq in E; lia). lia.
Qed.
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Lemma last_nz : forall la, - 2 ^ 31 <= la < 2 ^ 31 -> (0 <? szwrap 32 (la mod 2 ^ 32) mod 2 ^ 64) = negb (la =? 0).
Proof.
  intros la H. rewrite szwrap_mod by lia. rewrite szwrap_small by (cbn; lia).
  change (2 ^ 64) with 18446744073709551616. change (2 ^ 31) with 2147483648 in H.
  destruct (Z.eqb_spec la 0) as [->|NE]; cbn [negb]; [reflexivity|]. apply Z.ltb_lt. lia.
Qed.
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Lemma lor01 : forall b3 b4 : bool, Z.lor (if b3 then 1 else 0) (if b4 then 1 else 0) = (if b3 || b4 then 1 else 0).
Proof. intros [|] [|]; reflexivity. Qed.
Lemma dtv_exec : forall bi la mo, - 2 ^ 31 <= la < 2 ^ 31 -> 0 <= mo ->
  (if 0 <? szwrap 32 (la mod 2 ^ 32) mod 2 ^ 64 then 1 else 0) * 2 ^ 6 + bi + (if Z.lxor mo 16191 <? 1 then 1 else 0) * 2 ^ 7
  + Z.lor (if Z.lxor mo 16199 <? 1 then 1 else 0) (if Z.lxor mo 16194 <? 1 then 1 else 0) * 2 ^ 8
  = bi + (if negb (la =? 0) then 64 else 0) + (if mo =? TYPE then 128 else 0) + (if (mo =? LEN_) || (mo =? COPY_) then 256 else 0).
Proof.
  intros bi la mo Hla Hmo. rewrite last_nz by exact Hla. rewrite !lxor_eqb by lia. unfold TYPE, LEN_, COPY_.
  rewrite lor01. destruct (negb (la =? 0)); destruct (mo =? 16191); destruct ((mo =? 16199) || (mo =? 16194)); lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition cR (c : icall) (r : iregs) : icall :=
  icset_avail_in (icset_next_in (icset_avail_out (icset_next_out c (ir_put r)) (ir_left r)) (ir_next r)) (ir_have r).
Definition sR (s : inflate_state) (r : iregs) : inflate_state := iset_bits (iset_hold s (ir_hold r)) (ir_bits r).
Lemma RESTORE_eq : forall s c r, RESTORE (mkW s c r) = mkW (sR s r) (cR c r) r.
Proof. intros. reflexivity. Qed.
Lemma cR_fields : forall c r,
  ic_avail_in (cR c r) = ir_have r /\ ic_next_in (cR c r) = ir_next r /\ ic_next_out (cR c r) = ir_put r /\ ic_avail_out (cR c r) = ir_left r
  /\ ic_input (cR c r) = ic_input c /\ ic_outbuf (cR c r) = ic_outbuf c /\ ic_total_in (cR c r) = ic_total_in c
  /\ ic_total_out (cR c r) = ic_total_out c /\ ic_adler (cR c r) = ic_adler c /\ ic_msg (cR c r) = ic_msg c /\ ic_data_type (cR c r) = ic_data_type c.
Proof. intros c r. destruct c; repeat split; reflexivity. Qed.
Lemma sR_fields : forall s r,
  is_bits (sR s r) = ir_bits r /\ is_hold (sR s r) = ir_hold r /\ is_mode (sR s r) = is_mode s /\ is_last (sR s r) = is_last s
  /\ is_wrap (sR s r) = is_wrap s /\ is_wbits (sR s r) = is_wbits s /\ is_flags (sR s r) = is_flags s /\ is_havedict (sR s r) = is_havedict s
  /\ is_total (sR s r) = is_total s /\ is_check (sR s r) = is_check s /\ is_wsize (sR s r) = is_wsize s /\ is_whave (sR s r) = is_whave s
  /\ is_wnext (sR s r) = is_wnext s /\ is_window (sR s r) = is_window s /\ is_window_blk (sR s r) = is_window_blk s.
Proof. intros s r. destruct s; repeat split; reflexivity. Qed.

Section Leave.
  Variable v : icv.
  Hypothesis C : ictx v.

  Local Abbreviation NI := (cv_NI v). Local Abbreviation NO := (cv_NO v).

  (* [comment removed for export] *)
  Definition sT (s : inflate_state) (r : iregs) : inflate_state := iset_total s (wrap64 (is_total s + (ir_out r - ir_left r))).
  Definition cT (c : icall) (r : iregs) : icall :=
    icset_total_out (icset_total_in c (wrap64 (ic_total_in c + wrap32 (NI - IPAD - ir_have r)))) (wrap64 (ic_total_out c + (ir_out r - ir_left r))).
  (* [comment removed for export] *)
  Definition noupd (s : inflate_state) (r : iregs) : bool := (ir_out r - ir_left r =? 0) || (Z.land (is_wrap s) 4 =? 0).   (* E10: was `is_wrap s =? 1` *)
  (* [comment removed for export] *)
  Definition dtv (s : inflate_state) : Z :=
    is_bits s + (if negb (is_last s =? 0) then 64 else 0) + (if is_mode s =? TYPE then 128 else 0)
    + (if (is_mode s =? LEN_) || (is_mode s =? COPY_) then 256 else 0).
  (* [comment removed for export] *)
  Definition retv (flush : Z) (r : iregs) : Z :=
    if (((wrap32 (NI - IPAD - ir_have r) =? 0) && (ir_out r - ir_left r =? 0)) || (flush =? Z_FINISH)) && (ir_ret r =? Z_OK) then Z_BUF_ERROR else ir_ret r.

  (* [comment removed for export] *)
  Definition MT1 (s : inflate_state) (c : icall) (r : iregs) (M : word -> option byte) : word -> option byte :=
    let in_ := wrap32 (NI - IPAD - ir_have r) in let out := ir_out r - ir_left r in
    wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M
      (zw (cv_ZP v)) (Z_to_le_bytes 8 (cv_I0 v + ir_next r)))
      (zw (cv_ZP v + 8)) (Z_to_le_bytes 4 (ir_have r)))
      (zw (cv_ZP v + 16)) (Z_to_le_bytes 8 (wrap64 (ic_total_in c + in_))))
      (zw (cv_ZP v + 24)) (Z_to_le_bytes 8 (cv_P0 v + ir_put r)))
      (zw (cv_ZP v + 32)) (Z_to_le_bytes 4 (ir_left r)))
      (zw (cv_ZP v + 40)) (Z_to_le_bytes 8 (wrap64 (ic_total_out c + out))))
      (zw (cv_S v + 48)) (Z_to_le_bytes 8 (wrap64 (is_total s + out))))
      (zw (cv_S v + 96)) (Z_to_le_bytes 8 (ir_hold r)))
      (zw (cv_S v + 104)) (Z_to_le_bytes 4 (ir_bits r)).

  Lemma MT1_other : forall s c r M (x : word),
    ~ (cv_S v <= bv_unsigned x < cv_S v + 7176) -> ~ (cv_ZP v <= bv_unsigned x < cv_ZP v + 112) ->
    MT1 s c r M x = M x.
  Proof.
    intros s c r M x N2 N3. pose proof (ic_S _ C) as CS. pose proof (ic_ZP _ C) as CZP. pose proof (u64_range x).
    unfold MT1. rewrite !wbytes_inside; [reflexivity | lia | cbn; lia | cbn; lia | lia | cbn; lia | cbn; lia | lia | cbn; lia | cbn; lia
                                     | lia | cbn; lia | cbn; lia | lia | cbn; lia | cbn; lia | lia | cbn; lia | cbn; lia
                                     | lia | cbn; lia | cbn; lia | lia | cbn; lia | cbn; lia | lia | cbn; lia | cbn; lia].
  Qed.
  Lemma MT1_grows : forall s c r M (x : word), M x <> None -> MT1 s c r M x <> None.
  Proof. intros s c r M x Hx. unfold MT1. repeat apply wbytes_grows. exact Hx. Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma icset_total_in_facts : forall c m,
    ic_next_in (icset_total_in c m) = ic_next_in c /\ ic_avail_in (icset_total_in c m) = ic_avail_in c
    /\ ic_next_out (icset_total_in c m) = ic_next_out c /\ ic_avail_out (icset_total_in c m) = ic_avail_out c
    /\ ic_input (icset_total_in c m) = ic_input c /\ ic_outbuf (icset_total_in c m) = ic_outbuf c
    /\ ic_total_out (icset_total_in c m) = ic_total_out c /\ ic_adler (icset_total_in c m) = ic_adler c
    /\ ic_msg (icset_total_in c m) = ic_msg c /\ ic_data_type (icset_total_in c m) = ic_data_type c
    /\ ic_total_in (icset_total_in c m) = m.
  Proof. intros c m. destruct c. repeat split; reflexivity. Qed.
  Lemma icset_data_type_facts : forall c m,
    ic_next_in (icset_data_type c m) = ic_next_in c /\ ic_avail_in (icset_data_type c m) = ic_avail_in c
    /\ ic_next_out (icset_data_type c m) = ic_next_out c /\ ic_avail_out (icset_data_type c m) = ic_avail_out c
    /\ ic_input (icset_data_type c m) = ic_input c /\ ic_outbuf (icset_data_type c m) = ic_outbuf c
    /\ ic_total_out (icset_data_type c m) = ic_total_out c /\ ic_adler (icset_data_type c m) = ic_adler c
    /\ ic_msg (icset_data_type c m) = ic_msg c /\ ic_total_in (icset_data_type c m) = ic_total_in c
    /\ ic_data_type (icset_data_type c m) = m.
  Proof. intros c m. destruct c. repeat split; reflexivity. Qed.

  Lemma LMEM_store_total_in : forall s c r M m,
    LMEM v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v ->
    LMEM v (mkW s (icset_total_in c m) r) (wbytes M (zw (cv_ZP v + 16)) (Z_to_le_bytes 8 m)).
  Proof.
    intros s c r M m HM Hput.
    open_ictx C. open_lmem HM.
    pose proof (icset_total_in_facts c m) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11).
    constructor; cbn [w_s w_c w_r]; rewrite ?F1, ?F2, ?F3, ?F4, ?F5, ?F6.
    - intros x Hx. rewrite wbytes_inside; [exact (Mrod x Hx) | lia | cbn; lia |]. unfold offimg, IMG6P_TOP in CoZ. unfold ROD6P_LO, ROD6P_HI in Hx. clear - Hx CoZ CZP. cbn. lia.
    - unfold is6_scalars in *. apply (fields_write_other DPImg.psegs _ _ is6_layout _ is6_SIZE _ _ Msc is6_layout_within); [lia | unfold is6_SIZE; lia | lia | cbn; lia |].
      unfold sep in CZS. unfold is6_SIZE. clear - CZS CZP CS. cbn. lia.
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mlens); [cbn; lia | lia | lia | lia | cbn; lia | unfold sep in CZS; cbn; lia].
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mwork); [cbn; lia | lia | lia | lia | cbn; lia | unfold sep in CZS; cbn; lia].
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mcodes); [cbn; lia | lia | lia | lia | cbn; lia | unfold sep in CZS; cbn; lia].
    - intros Hwn. apply (cells_write_other _ _ _ _ _ _ _ _ _ (Mwin Hwn)); [cbn; lia | lia | lia | lia | cbn; lia |]. unfold sep in CZW. cbn. lia.
    - destruct (Z.eq_dec (cv_NI v) 0) as [E0|E0]; [rewrite E0; apply cells_nil|].
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Minp); [cbn; lia | lia | lia | lia | cbn; lia |]. unfold sep in CZI. cbn. lia.
    - destruct (Z.eq_dec (ir_put r) 0) as [E0|E0]; [rewrite E0; apply cells_nil|].
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Mout); [cbn; lia | lia | lia | lia | cbn; lia |]. unfold sep in CZO. cbn. lia.
    - unfold izs6p in *. rewrite F7, F8, F9, ?F10, F11.
      destruct Mzs as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & Z48 & Z56 & Z64 & Z72 & Z80 & Z96 & Z88).
      repeat match goal with |- _ /\ _ => split end;
        try (eapply cell_write_other; [eassumption | lia | cbn; lia | lia | cbn; lia | cbn; lia]).
      apply cell_write_same; [lia | cbn; lia].
    - apply (iframe6p_other v C); [exact Mfr | lia | cbn; lia | unfold iframe6p_ok, INF_FRAME; unfold sep in CfZ; cbn; lia].
    - (* [comment removed for export] *) pose proof (ic_sp _ C) as Csp_o; unfold INF_FRAME, INF_SCRATCH, IMG6P_TOP in Csp_o, Moutc |- *; apply (cell_write_other _ _ _ _ _ _ _ Moutc); [lia | cbn; lia | lia | cbn; lia | unfold sep in CfZ; cbn; lia].
    - apply mapped_wbytes. exact Mmap_f.
    - apply mapped_wbytes. exact Mmap_Z.
    - apply mapped_wbytes. exact Mmap_S.
    - apply mapped_wbytes. exact Mmap_P.
    - intros Hwn. apply mapped_wbytes. exact (Mmap_W Hwn).
  Qed.

  Lemma LMEM_store_dt : forall s c r M m bs,
    LMEM v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v -> length bs = 4%nat ->
    bs = Z_to_le_bytes 4 m ->
    LMEM v (mkW s (icset_data_type c m) r) (wbytes M (zw (cv_ZP v + 88)) bs).
  Proof.
    intros s c r M m bs HM Hput Hl Ebs.
    open_ictx C. open_lmem HM.
    pose proof (icset_data_type_facts c m) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11).
    constructor; cbn [w_s w_c w_r]; rewrite ?F1, ?F2, ?F3, ?F4, ?F5, ?F6.
    - intros x Hx. rewrite wbytes_inside; [exact (Mrod x Hx) | lia | rewrite Hl; cbn; lia |]. unfold offimg, IMG6P_TOP in CoZ. unfold ROD6P_LO, ROD6P_HI in Hx. clear - Hx CoZ CZP Hl. rewrite Hl. cbn. lia.
    - unfold is6_scalars in *. apply (fields_write_other DPImg.psegs _ _ is6_layout _ is6_SIZE _ _ Msc is6_layout_within); [lia | unfold is6_SIZE; lia | lia | rewrite Hl; cbn; lia |].
      unfold sep in CZS. unfold is6_SIZE. clear - CZS CZP CS Hl. rewrite Hl. cbn. lia.
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mlens); [cbn; lia | lia | lia | lia | rewrite Hl; cbn; lia | unfold sep in CZS; rewrite Hl; cbn; lia].
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mwork); [cbn; lia | lia | lia | lia | rewrite Hl; cbn; lia | unfold sep in CZS; rewrite Hl; cbn; lia].
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mcodes); [cbn; lia | lia | lia | lia | rewrite Hl; cbn; lia | unfold sep in CZS; rewrite Hl; cbn; lia].
    - intros Hwn. apply (cells_write_other _ _ _ _ _ _ _ _ _ (Mwin Hwn)); [cbn; lia | lia | lia | lia | rewrite Hl; cbn; lia |]. unfold sep in CZW. rewrite Hl. cbn. lia.
    - destruct (Z.eq_dec (cv_NI v) 0) as [E0|E0]; [rewrite E0; apply cells_nil|].
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Minp); [cbn; lia | lia | lia | lia | rewrite Hl; cbn; lia |]. unfold sep in CZI. rewrite Hl. cbn. lia.
    - destruct (Z.eq_dec (ir_put r) 0) as [E0|E0]; [rewrite E0; apply cells_nil|].
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Mout); [cbn; lia | lia | lia | lia | rewrite Hl; cbn; lia |]. unfold sep in CZO. rewrite Hl. cbn. lia.
    - unfold izs6p in *. rewrite F7, F8, F9, F10, F11.
      destruct Mzs as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & Z48 & Z56 & Z64 & Z72 & Z80 & Z96 & Z88).
      repeat match goal with |- _ /\ _ => split end;
        try (eapply cell_write_other; [eassumption | lia | cbn; lia | lia | rewrite Hl; cbn; lia | rewrite Hl; cbn; lia]).
      rewrite Ebs. apply cell_write_same; [lia | cbn; lia].
    - apply (iframe6p_other v C); [exact Mfr | lia | rewrite Hl; cbn; lia | unfold iframe6p_ok, INF_FRAME; unfold sep in CfZ; rewrite Hl; cbn; lia].
    - (* [comment removed for export] *) pose proof (ic_sp _ C) as Csp_o; unfold INF_FRAME, INF_SCRATCH, IMG6P_TOP in Csp_o, Moutc |- *; apply (cell_write_other _ _ _ _ _ _ _ Moutc); [lia | rewrite ?Hl; cbn; lia | lia | rewrite ?Hl; cbn; lia | unfold sep in CfZ; rewrite ?Hl; cbn; lia].
    - apply mapped_wbytes. exact Mmap_f.
    - apply mapped_wbytes. exact Mmap_Z.
    - apply mapped_wbytes. exact Mmap_S.
    - apply mapped_wbytes. exact Mmap_P.
    - intros Hwn. apply mapped_wbytes. exact (Mmap_W Hwn).
  Qed.

  (* [comment removed for export] *)
  Lemma LMEM_MT1 : forall s c r M,
    LMEM v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v ->
    LMEM v (mkW (sT (sR s r) r) (cT (cR c r) r) r) (MT1 s c r M).
  Proof.
    intros s c r M HM Hput. pose proof (ic_S _ C) as CS.
    pose proof (LMEM_store_next_in v C s c r M (ir_next r) HM Hput) as H1. rewrite (Z.add_0_r (cv_ZP v)) in H1.
    pose proof (LMEM_store_avail_in v C s _ r _ (ir_have r) H1 Hput) as H2.
    pose proof (LMEM_store_total_in s _ r _ (wrap64 (ic_total_in c + wrap32 (NI - IPAD - ir_have r))) H2 Hput) as H3.
    pose proof (LMEM_store_next_out v C s _ r _ (ir_put r) H3 Hput) as H4.
    pose proof (LMEM_store_avail_out v C s _ r _ (ir_left r) H4 Hput) as H5.
    pose proof (LMEM_store_total_out v C s _ r _ (wrap64 (ic_total_out c + (ir_out r - ir_left r))) H5 Hput) as H6.
    match type of H6 with LMEM _ (mkW _ ?c6 _) ?M6 =>
      replace (cT (cR c r) r) with c6 by (destruct c; reflexivity);
      assert (H7 : LMEM v (mkW (iset_total s (wrap64 (is_total s + (ir_out r - ir_left r)))) c6 r) (wbytes M6 (zw (cv_S v + 48)) (Z_to_le_bytes 8 (wrap64 (is_total s + (ir_out r - ir_left r))))))
    end.
    { eapply (LMEM_store_scalar v C s _ r _ _ 48 _ H6); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_total_h _ (cv_S v) _ s _ (lm_sc _ _ _ H6)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    match type of H7 with LMEM _ (mkW ?s7 ?c7 _) ?M7 =>
      assert (H8 : LMEM v (mkW (iset_hold s7 (ir_hold r)) c7 r) (wbytes M7 (zw (cv_S v + 96)) (Z_to_le_bytes 8 (ir_hold r))))
    end.
    { eapply (LMEM_store_scalar v C _ _ r _ _ 96 _ H7); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_hold_h _ (cv_S v) _ _ (ir_hold r) (lm_sc _ _ _ H7)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    replace (sT (sR s r) r) with (iset_bits (iset_hold (iset_total s (wrap64 (is_total s + (ir_out r - ir_left r)))) (ir_hold r)) (ir_bits r)) by (destruct s; reflexivity).
    unfold MT1.
    eapply (LMEM_store_scalar v C _ _ r _ _ 104 _ H8); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
    apply (is6p_upd_bits_h _ (cv_S v) _ _ (ir_bits r) (lm_sc _ _ _ H8)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia].
  Qed.

  Lemma sT_fields : forall s r,
    is_bits (sT s r) = is_bits s /\ is_hold (sT s r) = is_hold s /\ is_mode (sT s r) = is_mode s /\ is_last (sT s r) = is_last s
    /\ is_wrap (sT s r) = is_wrap s /\ is_wbits (sT s r) = is_wbits s /\ is_flags (sT s r) = is_flags s /\ is_check (sT s r) = is_check s
    /\ is_wsize (sT s r) = is_wsize s /\ is_window (sT s r) = is_window s /\ is_window_blk (sT s r) = is_window_blk s.
  Proof. intros s r. destruct s; repeat split; reflexivity. Qed.
  Lemma cT_fields : forall c r,
    ic_next_out (cT c r) = ic_next_out c /\ ic_input (cT c r) = ic_input c /\ ic_msg (cT c r) = ic_msg c
    /\ ic_next_in (cT c r) = ic_next_in c /\ ic_avail_in (cT c r) = ic_avail_in c /\ ic_avail_out (cT c r) = ic_avail_out c
    /\ ic_outbuf (cT c r) = ic_outbuf c.
  Proof. intros c r. destruct c; repeat split; reflexivity. Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma lv_T1 : forall s c r R M,
    LMEM v (mkW s c r) M -> LREG_leave v (mkW s c r) R -> RINV NI NO r -> CINV NI NO c ->
    ir_in r = NI -> (is_wrap s = 5 \/ is_wrap s = 1 \/ is_wrap s = 0 \/ is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7) ->
    (is_wrap s = 5 -> is_flags s = 0 \/ ir_out r = ir_left r) ->
    0 <= is_total s < 2 ^ 64 -> 0 <= is_check s < 2 ^ 64 -> - 2 ^ 31 <= ir_ret r < 2 ^ 31 -> - 2 ^ 31 <= is_flags s < 2 ^ 31 ->
    let out := ir_out r - ir_left r in
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 pc6p_leave) M s6p_rom)
                     (mkst R1 (Z_to_bv 64 (if noupd s r then (addr! (AddrP.f_inflate + 0x1c1c))
                                          else if is_flags s =? 0 then A6P_ADLER32 else A6P_CRC32)) (MT1 s c r M) s6p_rom)   (* E12: crc32 if flags <> 0 *)
      /\ LMEM v (mkW (sT (sR s r) r) (cT (cR c r) r) r) (MT1 s c r M)
      /\ (forall rg : reg, reg_in rg [1; 10; 11; 12; 13; 14; 20; 21; 22; 25]%bv = false -> getr R1 rg = getr R rg)
      /\ getr R1 21 = zw (NI - IPAD) /\ getr R1 25 = zw (ir_out r) /\ getr R1 20 = zw out /\ getr R1 2 = zw (cv_sp v - 224)
      /\ getr R1 9 = zw (ir_ret r) /\ getr R1 18 = zw (ir_have r) /\ getr R1 19 = zw (cv_P0 v + ir_put r) /\ getr R1 8 = zw (cv_S v)
      /\ getr R1 24 = zw (ir_bits r) /\ getr R1 3 = getr (cv_R0 v) 3 /\ getr R1 4 = getr (cv_R0 v) 4
      /\ (noupd s r = true -> getr R1 10 = zw (cv_ZP v) /\ getr R1 11 = zw (cv_flush v) /\ getr R1 1 = zw (ir_left r))
      /\ (noupd s r = false -> getr R1 10 = zw (is_check s) /\ getr R1 11 = zw (cv_P0 v + (ir_put r - out)) /\ getr R1 12 = zw out
                     /\ getr R1 1 = zw (if is_flags s =? 0 then (addr! (AddrP.f_inflate + 0x1c00)) else (addr! (AddrP.f_inflate + 0x1bf8)))
                     /\ getr R1 22 = zw (ir_left r)).
  Proof.
    intros s c r R M HM HR RI CI Hin Hw Hf Htot Hck Hret Hflr. cbv zeta.
    pose proof (pins_of_leave _ _ _ _ _ HR) as (P2 & P25 & P10 & P11 & P9 & P18 & P1 & P22 & P23 & P26 & P8 & P3 & P4).
    open_ictx C. pose proof HM as HM0. open_lmem HM. open_frame Mfr. open_zs Mzs. open_rinv RI. open_cinv CI. unfold mapped in *.
    pose proof (is6p_total_h _ _ _ _ Msc) as C40. pose proof (is6p_wrap_h _ _ _ _ Msc) as C16.
    pose proof (is6p_flags_h _ _ _ _ Msc) as C24. pose proof (is6p_check_h _ _ _ _ Msc) as C32.
    assert (Hput : 0 <= ir_put r <= NO) by (clear - Rpt0 Rpl Rlf0; lia).
    assert (Hout : 0 <= ir_out r - ir_left r <= ir_put r /\ ir_out r - ir_left r < 2 ^ 31) by (clear - Rout Routp Rpt0 Rpl Rlf0 CP0; lia).
    assert (HinB : - IPAD <= NI - IPAD - ir_have r < 2 ^ 31) by (clear - Rnx0 Rhv0 Rnh CI0; lia).
    assert (P8' : getr R 9 = zw (ir_ret r mod 2 ^ 64)) by (rewrite zw_mod; exact P8).
    assert (Hrm : 0 <= ir_ret r mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
    pose proof (LMEM_MT1 s c r M HM0 Hput) as HM9.
    Local Ltac t1_regs HR1 Hfr1 P8 P9 P18 P25 P23 P3 P4 :=
      let Q20 := fresh "Q20" in let Q24 := fresh "Q24" in let Q19 := fresh "Q19" in
      split; [fr_weak Hfr1|];
      split; [symex_reg HR1 (21%bv : reg) as Q20; exact Q20|];
      split; [symex_reg HR1 (25%bv : reg) as Q24; exact Q24|];
      split; [symex_reg HR1 (20%bv : reg) as Q19; rewrite Q19; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; first [reflexivity | f_equal; lia]|];
      split; [rewrite (Hfr1 (2%bv : reg) eq_refl); assumption|];
      split; [rewrite (Hfr1 (9%bv : reg) eq_refl); exact P8|];
      split; [rewrite (Hfr1 (18%bv : reg) eq_refl); exact P9|];
      split; [rewrite (Hfr1 (19%bv : reg) eq_refl); exact P18|];
      split; [rewrite (Hfr1 (8%bv : reg) eq_refl); exact P25|];
      split; [rewrite (Hfr1 (24%bv : reg) eq_refl); exact P23|];
      split; [rewrite (Hfr1 (3%bv : reg) eq_refl); exact P3|];
      split; [rewrite (Hfr1 (4%bv : reg) eq_refl); exact P4|].
    Local Ltac t1_ms Hms1 Hout HinB :=
      rewrite <- ?(wrap32_mod (NI - IPAD - ir_have _)) in Hms1;
      rewrite ?(Z.mod_small (ir_out _ - ir_left _) (2 ^ 32)) in Hms1 by (clear - Hout; lia);
      rewrite ?szwrap32_small in Hms1 by (clear - HinB Hout; lia);
      rewrite <- ?(wrap32_mod (NI - IPAD - ir_have _)) in Hms1;
      rewrite ?(Z.mod_small (ir_out _ - ir_left _) (2 ^ 32)) in Hms1 by (clear - Hout; lia);
      rewrite <- ?(le8_wrap64 (ic_total_in _ + _)), <- ?(le8_wrap64 (ic_total_out _ + _)), <- ?(le8_wrap64 (is_total _ + _)) in Hms1.
    (*     (         ,      run split): the 12 walks below all start with the straight-line prefix inflate+0x1b70 ..
       +0x1bd4 (6 loads, 12 stores; 5.7 of each walk's 6.5 s u, scratch round p4). LEG 1 walks it ONCE here, the wrap byte
       symbolic; each case then walks only its tail from +0x1bd4 (LEG 2), and t1_join joins the two runs for the
       unchanged post (Hms1 by msteps_trans, Hfr1 the composed frame) *)
    Local Ltac t1_join Hmslg Hfrlg Hms2 Hfr2 Hms1 Hfr1 :=
      lazymatch type of Hmslg with msteps ?sg ?a _ => lazymatch type of Hms2 with msteps _ _ ?c =>
        assert (Hms1 : msteps sg a c) by (eapply msteps_trans; [exact Hmslg | exact Hms2]) end end;
      lazymatch type of Hfrlg with forall rg : reg, reg_in rg ?L1 = false -> getr ?Rb rg = getr ?Ra rg =>
      lazymatch type of Hfr2 with forall rg : reg, reg_in rg ?L2 = false -> getr ?Rc rg = getr _ rg =>
        assert (Hfr1 : forall rg : reg, reg_in rg (L2 ++ L1) = false -> getr Rc rg = getr Ra rg)
          by (let q := fresh "q" in let Hq := fresh "Hq" in intros q Hq; apply reg_in_app in Hq as [Ha Hb];
              rewrite (Hfr2 q Ha); exact (Hfrlg q Hb)) end end.
    assert (Hwr : 0 <= is_wrap s < 8) by (clear - Hw; lia).
    pose proof (code_read_op DPImg.psegs M (cv_S v + 16) (is_wrap s) C16) as R16L. rewrite code_op_eq in R16L.
    rewrite (Z.mod_small (is_wrap s) 256) in R16L by lia.
    let Tw := type of Hw in change (@id Prop Tw) in Hw.
    l1sx_armP lv_pins (ilSx [(addr! (AddrP.f_inflate + 0x1bd4))] []) 30%nat (@nil bool)
      [RVal (EVar 46%nat); RVal (EVar 42%nat); RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (EVar 50%nat)]
      (@nil (Z * expr)) [(45%nat, 2 ^ 64); (46%nat, 2 ^ 31); (47%nat, 2 ^ 64); (48%nat, 2 ^ 64); (49%nat, 2 ^ 64); (50%nat, 8)] v r
      [ir_ret r mod 2 ^ 64; NI - IPAD; ic_total_in c; ic_total_out c; is_total s; is_wrap s] NoVals F0
      (mkst R (Z_to_bv 64 pc6p_leave) M s6p_rom) Rlg HRlg Hfrlg Hmslg.
    (* the rg assertion (l1sx_ob_sok 2.60 s u, round z21) cut into its 12 tagged conjuncts (goals 5-16,       p11),
       three groups, last first *)
    5: l1sx_cut_sok. 13-16: l1sx_go. 9-12: l1sx_go. 5-8: l1sx_go.
    4: l1sx_ob_fb. 3: l1sx_ob_vb. 2: l1sx_ob_pins. 1: l1sx_ob_sc.
    all: try arm_side.
    unfold id in Hw.
    symex_reg HRlg (21%bv : reg) as QL21. symex_reg HRlg (25%bv : reg) as QL25. symex_reg HRlg (20%bv : reg) as QL20.
    symex_reg HRlg (12%bv : reg) as QL12. symex_reg HRlg (14%bv : reg) as QL14.
    rewrite szwrap32_small in QL20 by (clear - Hout; lia).
    rewrite (Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) in QL12 by (clear - Hout; lia).
    assert (BL2 : getr Rlg 2 = zw (cv_sp v - 224)) by (rewrite (Hfrlg (2%bv : reg) eq_refl); exact P2).
    assert (BL8 : getr Rlg 8 = zw (cv_S v)) by (rewrite (Hfrlg (8%bv : reg) eq_refl); exact P25).
    assert (BL10 : getr Rlg 10 = zw (cv_ZP v)) by (rewrite (Hfrlg (10%bv : reg) eq_refl); exact P10).
    assert (BL11 : getr Rlg 11 = zw (cv_flush v)) by (rewrite (Hfrlg (11%bv : reg) eq_refl); exact P11).
    assert (BL18 : getr Rlg 18 = zw (ir_have r)) by (rewrite (Hfrlg (18%bv : reg) eq_refl); exact P9).
    assert (BL19 : getr Rlg 19 = zw (cv_P0 v + ir_put r)) by (rewrite (Hfrlg (19%bv : reg) eq_refl); exact P18).
    assert (BL1 : getr Rlg 1 = zw (ir_left r)) by (rewrite (Hfrlg (1%bv : reg) eq_refl); exact P1).
    assert (BL23 : getr Rlg 23 = zw (ir_hold r)) by (rewrite (Hfrlg (23%bv : reg) eq_refl); exact P22).
    assert (BL24 : getr Rlg 24 = zw (ir_bits r)) by (rewrite (Hfrlg (24%bv : reg) eq_refl); exact P23).
    assert (BL27 : getr Rlg 27 = zw (cv_I0 v + ir_next r)) by (rewrite (Hfrlg (27%bv : reg) eq_refl); exact P26).
    assert (BL9 : getr Rlg 9 = zw (ir_ret r mod 2 ^ 64)) by (rewrite (Hfrlg (9%bv : reg) eq_refl); exact P8').
    (* the flags and check cells (C24, C32) carried through leg 1's 12 stores, for LEG 2's reads in the 50-step cases *)
    (* (one sentence per cell; each store's disjointness from CZS alone, sep_solve only as a fallback: the sep_solve
       form was 26-30 s u in one sentence, profile round p6) *)
    lazymatch type of Hmslg with msteps _ _ (mkst _ _ ?ML _) =>
      lazymatch type of C24 with cell ?sg _ ?a ?w ?vv =>
        assert (C24L : cell sg ML a w vv)
          by (repeat (apply cell_write_other;
                      [ | lia | cbn; lia | lia | cbn; lia | cbn; first [ (clear - CZS; unfold sep in CZS; lia) | sep_solve ] ]);
              exact C24) end end.
    lazymatch type of Hmslg with msteps _ _ (mkst _ _ ?ML _) =>
      lazymatch type of C32 with cell ?sg _ ?a ?w ?vv =>
        assert (C32L : cell sg ML a w vv)
          by (repeat (apply cell_write_other;
                      [ | lia | cbn; lia | lia | cbn; lia | cbn; first [ (clear - CZS; unfold sep in CZS; lia) | sep_solve ] ]);
              exact C32) end end.
    destruct Hw as [Hw|[Hw|[Hw|[Hw|[Hw|[Hw|Hw]]]]]]; rewrite Hw in C16, QL14.
    2:{ (* wrap 1 (wrap & 4 = 0): no check update *)
      replace (noupd s r) with true by (unfold noupd; rewrite Hw; destruct (ir_out r - ir_left r =? 0); reflexivity).
      pose proof (code_read_op DPImg.psegs M (cv_S v + 16) 1 C16) as R16. rewrite code_op_eq in R16. change (1 mod 256) with 1 in R16.
      (* LEG 2 (          run split): the tail from +0x1bd4, wrap 1 *)
      lazymatch type of Hmslg with msteps _ _ ?stL =>
        l1sx_armP lv_pins ilL 40%nat [true]
          (@nil (option expr))
          [(21, EVar 46%nat); (25, EVar 42%nat); (20, EVar 50%nat); (12, EVar 50%nat); (14, ELit 0)]
          [(45%nat, 2 ^ 64); (46%nat, 2 ^ 31); (47%nat, 2 ^ 64); (48%nat, 2 ^ 64); (49%nat, 2 ^ 64); (50%nat, 2 ^ 31)] v r
          [ir_ret r mod 2 ^ 64; NI - IPAD; ic_total_in c; ic_total_out c; is_total s; ir_out r - ir_left r] NoVals F0
          stL R1 HR1 Hfr2 Hms2 end.
        5: l1sx_ob_sok. 4: l1sx_ob_fb. 3: l1sx_ob_vb. 2: l1sx_ob_pins. 1: l1sx_ob_sc.
      all: try arm_side.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTT1w1" G end.
      t1_join Hmslg Hfrlg Hms2 Hfr2 Hms1 Hfr1. t1_ms Hms1 Hout HinB.
      exists R1. split; [unfold MT1; by_run Hms1|]. split; [exact HM9|].
      t1_regs HR1 Hfr1 P8 P9 P18 P25 P23 P3 P4.
      split; [intros _; split; [rewrite (Hfr1 (10%bv : reg) eq_refl); exact P10 | split; [rewrite (Hfr1 (11%bv : reg) eq_refl); exact P11 | rewrite (Hfr1 (1%bv : reg) eq_refl); exact P1]]|].
      intros X; discriminate X. }
    2:{ (* wrap 0 (wrap & 4 = 0): no check update *)
      replace (noupd s r) with true by (unfold noupd; rewrite Hw; destruct (ir_out r - ir_left r =? 0); reflexivity).
      pose proof (code_read_op DPImg.psegs M (cv_S v + 16) 0 C16) as R16. rewrite code_op_eq in R16. change (0 mod 256) with 0 in R16.
      (* LEG 2 (          run split): the tail from +0x1bd4, wrap 0 *)
      lazymatch type of Hmslg with msteps _ _ ?stL =>
        l1sx_armP lv_pins ilL 40%nat [true]
          (@nil (option expr))
          [(21, EVar 46%nat); (25, EVar 42%nat); (20, EVar 50%nat); (12, EVar 50%nat); (14, ELit 0)]
          [(45%nat, 2 ^ 64); (46%nat, 2 ^ 31); (47%nat, 2 ^ 64); (48%nat, 2 ^ 64); (49%nat, 2 ^ 64); (50%nat, 2 ^ 31)] v r
          [ir_ret r mod 2 ^ 64; NI - IPAD; ic_total_in c; ic_total_out c; is_total s; ir_out r - ir_left r] NoVals F0
          stL R1 HR1 Hfr2 Hms2 end.
        5: l1sx_ob_sok. 4: l1sx_ob_fb. 3: l1sx_ob_vb. 2: l1sx_ob_pins. 1: l1sx_ob_sc.
      all: try arm_side.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTT1w0" G end.
      t1_join Hmslg Hfrlg Hms2 Hfr2 Hms1 Hfr1. t1_ms Hms1 Hout HinB.
      exists R1. split; [unfold MT1; by_run Hms1|]. split; [exact HM9|].
      t1_regs HR1 Hfr1 P8 P9 P18 P25 P23 P3 P4.
      split; [intros _; split; [rewrite (Hfr1 (10%bv : reg) eq_refl); exact P10 | split; [rewrite (Hfr1 (11%bv : reg) eq_refl); exact P11 | rewrite (Hfr1 (1%bv : reg) eq_refl); exact P1]]|].
      intros X; discriminate X. }
    2:{ (* wrap 2 (wrap & 4 = 0): no check update *)
      replace (noupd s r) with true by (unfold noupd; rewrite Hw; destruct (ir_out r - ir_left r =? 0); reflexivity).
      pose proof (code_read_op DPImg.psegs M (cv_S v + 16) 2 C16) as R16. rewrite code_op_eq in R16. change (2 mod 256) with 2 in R16.
      (* LEG 2 (          run split): the tail from +0x1bd4, wrap 2 *)
      lazymatch type of Hmslg with msteps _ _ ?stL =>
        l1sx_armP lv_pins ilL 40%nat [true]
          (@nil (option expr))
          [(21, EVar 46%nat); (25, EVar 42%nat); (20, EVar 50%nat); (12, EVar 50%nat); (14, ELit 0)]
          [(45%nat, 2 ^ 64); (46%nat, 2 ^ 31); (47%nat, 2 ^ 64); (48%nat, 2 ^ 64); (49%nat, 2 ^ 64); (50%nat, 2 ^ 31)] v r
          [ir_ret r mod 2 ^ 64; NI - IPAD; ic_total_in c; ic_total_out c; is_total s; ir_out r - ir_left r] NoVals F0
          stL R1 HR1 Hfr2 Hms2 end.
        5: l1sx_ob_sok. 4: l1sx_ob_fb. 3: l1sx_ob_vb. 2: l1sx_ob_pins. 1: l1sx_ob_sc.
      all: try arm_side.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTT1w2" G end.
      t1_join Hmslg Hfrlg Hms2 Hfr2 Hms1 Hfr1. t1_ms Hms1 Hout HinB.
      exists R1. split; [unfold MT1; by_run Hms1|]. split; [exact HM9|].
      t1_regs HR1 Hfr1 P8 P9 P18 P25 P23 P3 P4.
      split; [intros _; split; [rewrite (Hfr1 (10%bv : reg) eq_refl); exact P10 | split; [rewrite (Hfr1 (11%bv : reg) eq_refl); exact P11 | rewrite (Hfr1 (1%bv : reg) eq_refl); exact P1]]|].
      intros X; discriminate X. }
    2:{ (* wrap 3 (wrap & 4 = 0): no check update *)
      replace (noupd s r) with true by (unfold noupd; rewrite Hw; destruct (ir_out r - ir_left r =? 0); reflexivity).
      pose proof (code_read_op DPImg.psegs M (cv_S v + 16) 3 C16) as R16. rewrite code_op_eq in R16. change (3 mod 256) with 3 in R16.
      (* LEG 2 (          run split): the tail from +0x1bd4, wrap 3 *)
      lazymatch type of Hmslg with msteps _ _ ?stL =>
        l1sx_armP lv_pins ilL 40%nat [true]
          (@nil (option expr))
          [(21, EVar 46%nat); (25, EVar 42%nat); (20, EVar 50%nat); (12, EVar 50%nat); (14, ELit 0)]
          [(45%nat, 2 ^ 64); (46%nat, 2 ^ 31); (47%nat, 2 ^ 64); (48%nat, 2 ^ 64); (49%nat, 2 ^ 64); (50%nat, 2 ^ 31)] v r
          [ir_ret r mod 2 ^ 64; NI - IPAD; ic_total_in c; ic_total_out c; is_total s; ir_out r - ir_left r] NoVals F0
          stL R1 HR1 Hfr2 Hms2 end.
        5: l1sx_ob_sok. 4: l1sx_ob_fb. 3: l1sx_ob_vb. 2: l1sx_ob_pins. 1: l1sx_ob_sc.
      all: try arm_side.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTT1w3" G end.
      t1_join Hmslg Hfrlg Hms2 Hfr2 Hms1 Hfr1. t1_ms Hms1 Hout HinB.
      exists R1. split; [unfold MT1; by_run Hms1|]. split; [exact HM9|].
      t1_regs HR1 Hfr1 P8 P9 P18 P25 P23 P3 P4.
      split; [intros _; split; [rewrite (Hfr1 (10%bv : reg) eq_refl); exact P10 | split; [rewrite (Hfr1 (11%bv : reg) eq_refl); exact P11 | rewrite (Hfr1 (1%bv : reg) eq_refl); exact P1]]|].
      intros X; discriminate X. }
    2:{
    replace (noupd s r) with (ir_out r - ir_left r =? 0) by (unfold noupd; rewrite Hw; destruct (ir_out r - ir_left r =? 0); reflexivity).
    pose proof (code_read_op DPImg.psegs M (cv_S v + 16) 6 C16) as R16. rewrite code_op_eq in R16. change (6 mod 256) with 6 in R16.
    destruct (Z.eqb_spec (ir_out r - ir_left r) 0) as [E0|E0].
    - (* wrap 6, out = left: no check update *)
      assert (Eol : ir_out r = ir_left r) by (clear - E0; lia).
      (* LEG 2 (          run split): the tail from +0x1bd4, wrap 6 *)
      lazymatch type of Hmslg with msteps _ _ ?stL =>
        l1sx_armP lv_pins ilL 40%nat [false; true]
          (@nil (option expr))
          [(21, EVar 46%nat); (25, EVar 42%nat); (20, EVar 50%nat); (12, EVar 50%nat); (14, ELit 4)]
          [(45%nat, 2 ^ 64); (46%nat, 2 ^ 31); (47%nat, 2 ^ 64); (48%nat, 2 ^ 64); (49%nat, 2 ^ 64); (50%nat, 2 ^ 31)] v r
          [ir_ret r mod 2 ^ 64; NI - IPAD; ic_total_in c; ic_total_out c; is_total s; ir_out r - ir_left r] NoVals F0
          stL R1 HR1 Hfr2 Hms2 end.
        5: l1sx_ob_sok. 4: l1sx_ob_fb. 3: l1sx_ob_vb. 2: l1sx_ob_pins. 1: l1sx_ob_sc.
      all: try arm_side.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTT1a6" G end.
      t1_join Hmslg Hfrlg Hms2 Hfr2 Hms1 Hfr1. t1_ms Hms1 Hout HinB.
      exists R1. split; [unfold MT1; by_run Hms1|]. split; [exact HM9|].
      t1_regs HR1 Hfr1 P8 P9 P18 P25 P23 P3 P4.
      split; [intros _; split; [rewrite (Hfr1 (10%bv : reg) eq_refl); exact P10 | split; [rewrite (Hfr1 (11%bv : reg) eq_refl); exact P11 | rewrite (Hfr1 (1%bv : reg) eq_refl); exact P1]]|].
      intros X; discriminate X.
    - (* wrap 6, out <> left: flags = 0: adler32; flags <> 0 (gzip): crc32 *)
      destruct (Z.eq_dec (is_flags s) 0) as [Hf0|Hfn].
      2:{ rewrite (proj2 (Z.eqb_neq _ _) Hfn).
      assert (Hfm : 0 <= is_flags s mod 2 ^ 32 < 2 ^ 32) by (apply Z.mod_pos_bound; lia).
      assert (Hfz : szwrap 32 (is_flags s mod 2 ^ 32) mod 2 ^ 64 <> 0).
      { rewrite szwrap32_of_mod32 by (clear - Hflr; lia). intros X. apply Hfn.
        destruct (Z_lt_le_dec (is_flags s) 0) as [Neg|Nn]; [exfalso; rewrite <- (Z.mod_unique (is_flags s) (2 ^ 64) (-1) (is_flags s + 2 ^ 64)) in X by (clear - Hflr Neg; lia); clear - X Hflr; lia | rewrite Z.mod_small in X by (clear - Hflr Nn; lia); exact X]. }
      (* LEG 2 (          run split): the tail from +0x1bd4, wrap 6 *)
      lazymatch type of Hmslg with msteps _ _ ?stL =>
        l1sx_armP lv_pins ilL 50%nat [false; false; false]
          [RVal (EVar 51%nat); RVal (EVar 50%nat)]
          [(21, EVar 46%nat); (25, EVar 42%nat); (20, EVar 52%nat); (12, EVar 52%nat); (14, ELit 4)]
          [(45%nat, 2 ^ 64); (46%nat, 2 ^ 31); (47%nat, 2 ^ 64); (48%nat, 2 ^ 64); (49%nat, 2 ^ 64); (50%nat, 2 ^ 64); (51%nat, 2 ^ 32); (52%nat, 2 ^ 31)] v r
          [ir_ret r mod 2 ^ 64; NI - IPAD; ic_total_in c; ic_total_out c; is_total s; is_check s; is_flags s mod 2 ^ 32; ir_out r - ir_left r] NoVals F0
          stL R1 HR1 Hfr2 Hms2 end.
        5: l1sx_ob_sok. 4: l1sx_ob_fb. 3: l1sx_ob_vb. 2: l1sx_ob_pins. 1: l1sx_ob_sc.
      all: try arm_side.
      all: try exact Hfz.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTT1c6" G end.
      t1_join Hmslg Hfrlg Hms2 Hfr2 Hms1 Hfr1. t1_ms Hms1 Hout HinB.
      exists R1. split; [unfold MT1; by_run Hms1|]. split; [exact HM9|].
      t1_regs HR1 Hfr1 P8 P9 P18 P25 P23 P3 P4.
      split; [intros X; discriminate X|].
      intros _. split; [symex_reg HR1 (10%bv : reg) as Q; exact Q|].
      split; [symex_reg HR1 (11%bv : reg) as Q; rewrite Q; rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); rewrite ?szwrap32_small by (clear - Hout; lia); rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); f_equal; lia|].
      split; [symex_reg HR1 (12%bv : reg) as Q; rewrite Q; rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); rewrite ?szwrap32_small by (clear - Hout; lia); rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); first [reflexivity | f_equal; lia]|].
      split; [symex_reg HR1 (1%bv : reg) as Q; exact Q|].
      symex_reg HR1 (22%bv : reg) as Q; exact Q.
      }
      rewrite Hf0 in C24. rewrite Hf0.
      (* LEG 2 (          run split): the tail from +0x1bd4, wrap 6 *)
      lazymatch type of Hmslg with msteps _ _ ?stL =>
        l1sx_armP lv_pins ilL 50%nat [false; false; true]
          [RVal (ELit 0); RVal (EVar 50%nat)]
          [(21, EVar 46%nat); (25, EVar 42%nat); (20, EVar 51%nat); (12, EVar 51%nat); (14, ELit 4)]
          [(45%nat, 2 ^ 64); (46%nat, 2 ^ 31); (47%nat, 2 ^ 64); (48%nat, 2 ^ 64); (49%nat, 2 ^ 64); (50%nat, 2 ^ 64); (51%nat, 2 ^ 31)] v r
          [ir_ret r mod 2 ^ 64; NI - IPAD; ic_total_in c; ic_total_out c; is_total s; is_check s; ir_out r - ir_left r] NoVals F0
          stL R1 HR1 Hfr2 Hms2 end.
        5: l1sx_ob_sok. 4: l1sx_ob_fb. 3: l1sx_ob_vb. 2: l1sx_ob_pins. 1: l1sx_ob_sc.
      all: try arm_side.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTT1b6" G end.
      t1_join Hmslg Hfrlg Hms2 Hfr2 Hms1 Hfr1. t1_ms Hms1 Hout HinB.
      exists R1. split; [unfold MT1; by_run Hms1|]. split; [exact HM9|].
      t1_regs HR1 Hfr1 P8 P9 P18 P25 P23 P3 P4.
      split; [intros X; discriminate X|].
      intros _. split; [symex_reg HR1 (10%bv : reg) as Q; exact Q|].
      split; [symex_reg HR1 (11%bv : reg) as Q; rewrite Q; rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); rewrite ?szwrap32_small by (clear - Hout; lia); rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); f_equal; lia|].
      split; [symex_reg HR1 (12%bv : reg) as Q; rewrite Q; rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); rewrite ?szwrap32_small by (clear - Hout; lia); rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); first [reflexivity | f_equal; lia]|].
      split; [symex_reg HR1 (1%bv : reg) as Q; exact Q|].
      symex_reg HR1 (22%bv : reg) as Q; exact Q.
    }
    2:{
    replace (noupd s r) with (ir_out r - ir_left r =? 0) by (unfold noupd; rewrite Hw; destruct (ir_out r - ir_left r =? 0); reflexivity).
    pose proof (code_read_op DPImg.psegs M (cv_S v + 16) 7 C16) as R16. rewrite code_op_eq in R16. change (7 mod 256) with 7 in R16.
    destruct (Z.eqb_spec (ir_out r - ir_left r) 0) as [E0|E0].
    - (* wrap 7, out = left: no check update *)
      assert (Eol : ir_out r = ir_left r) by (clear - E0; lia).
      (* LEG 2 (          run split): the tail from +0x1bd4, wrap 7 *)
      lazymatch type of Hmslg with msteps _ _ ?stL =>
        l1sx_armP lv_pins ilL 40%nat [false; true]
          (@nil (option expr))
          [(21, EVar 46%nat); (25, EVar 42%nat); (20, EVar 50%nat); (12, EVar 50%nat); (14, ELit 4)]
          [(45%nat, 2 ^ 64); (46%nat, 2 ^ 31); (47%nat, 2 ^ 64); (48%nat, 2 ^ 64); (49%nat, 2 ^ 64); (50%nat, 2 ^ 31)] v r
          [ir_ret r mod 2 ^ 64; NI - IPAD; ic_total_in c; ic_total_out c; is_total s; ir_out r - ir_left r] NoVals F0
          stL R1 HR1 Hfr2 Hms2 end.
        5: l1sx_ob_sok. 4: l1sx_ob_fb. 3: l1sx_ob_vb. 2: l1sx_ob_pins. 1: l1sx_ob_sc.
      all: try arm_side.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTT1a7" G end.
      t1_join Hmslg Hfrlg Hms2 Hfr2 Hms1 Hfr1. t1_ms Hms1 Hout HinB.
      exists R1. split; [unfold MT1; by_run Hms1|]. split; [exact HM9|].
      t1_regs HR1 Hfr1 P8 P9 P18 P25 P23 P3 P4.
      split; [intros _; split; [rewrite (Hfr1 (10%bv : reg) eq_refl); exact P10 | split; [rewrite (Hfr1 (11%bv : reg) eq_refl); exact P11 | rewrite (Hfr1 (1%bv : reg) eq_refl); exact P1]]|].
      intros X; discriminate X.
    - (* wrap 7, out <> left: flags = 0: adler32; flags <> 0 (gzip): crc32 *)
      destruct (Z.eq_dec (is_flags s) 0) as [Hf0|Hfn].
      2:{ rewrite (proj2 (Z.eqb_neq _ _) Hfn).
      assert (Hfm : 0 <= is_flags s mod 2 ^ 32 < 2 ^ 32) by (apply Z.mod_pos_bound; lia).
      assert (Hfz : szwrap 32 (is_flags s mod 2 ^ 32) mod 2 ^ 64 <> 0).
      { rewrite szwrap32_of_mod32 by (clear - Hflr; lia). intros X. apply Hfn.
        destruct (Z_lt_le_dec (is_flags s) 0) as [Neg|Nn]; [exfalso; rewrite <- (Z.mod_unique (is_flags s) (2 ^ 64) (-1) (is_flags s + 2 ^ 64)) in X by (clear - Hflr Neg; lia); clear - X Hflr; lia | rewrite Z.mod_small in X by (clear - Hflr Nn; lia); exact X]. }
      (* LEG 2 (          run split): the tail from +0x1bd4, wrap 7 *)
      lazymatch type of Hmslg with msteps _ _ ?stL =>
        l1sx_armP lv_pins ilL 50%nat [false; false; false]
          [RVal (EVar 51%nat); RVal (EVar 50%nat)]
          [(21, EVar 46%nat); (25, EVar 42%nat); (20, EVar 52%nat); (12, EVar 52%nat); (14, ELit 4)]
          [(45%nat, 2 ^ 64); (46%nat, 2 ^ 31); (47%nat, 2 ^ 64); (48%nat, 2 ^ 64); (49%nat, 2 ^ 64); (50%nat, 2 ^ 64); (51%nat, 2 ^ 32); (52%nat, 2 ^ 31)] v r
          [ir_ret r mod 2 ^ 64; NI - IPAD; ic_total_in c; ic_total_out c; is_total s; is_check s; is_flags s mod 2 ^ 32; ir_out r - ir_left r] NoVals F0
          stL R1 HR1 Hfr2 Hms2 end.
        5: l1sx_ob_sok. 4: l1sx_ob_fb. 3: l1sx_ob_vb. 2: l1sx_ob_pins. 1: l1sx_ob_sc.
      all: try arm_side.
      all: try exact Hfz.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTT1c7" G end.
      t1_join Hmslg Hfrlg Hms2 Hfr2 Hms1 Hfr1. t1_ms Hms1 Hout HinB.
      exists R1. split; [unfold MT1; by_run Hms1|]. split; [exact HM9|].
      t1_regs HR1 Hfr1 P8 P9 P18 P25 P23 P3 P4.
      split; [intros X; discriminate X|].
      intros _. split; [symex_reg HR1 (10%bv : reg) as Q; exact Q|].
      split; [symex_reg HR1 (11%bv : reg) as Q; rewrite Q; rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); rewrite ?szwrap32_small by (clear - Hout; lia); rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); f_equal; lia|].
      split; [symex_reg HR1 (12%bv : reg) as Q; rewrite Q; rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); rewrite ?szwrap32_small by (clear - Hout; lia); rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); first [reflexivity | f_equal; lia]|].
      split; [symex_reg HR1 (1%bv : reg) as Q; exact Q|].
      symex_reg HR1 (22%bv : reg) as Q; exact Q.
      }
      rewrite Hf0 in C24. rewrite Hf0.
      (* LEG 2 (          run split): the tail from +0x1bd4, wrap 7 *)
      lazymatch type of Hmslg with msteps _ _ ?stL =>
        l1sx_armP lv_pins ilL 50%nat [false; false; true]
          [RVal (ELit 0); RVal (EVar 50%nat)]
          [(21, EVar 46%nat); (25, EVar 42%nat); (20, EVar 51%nat); (12, EVar 51%nat); (14, ELit 4)]
          [(45%nat, 2 ^ 64); (46%nat, 2 ^ 31); (47%nat, 2 ^ 64); (48%nat, 2 ^ 64); (49%nat, 2 ^ 64); (50%nat, 2 ^ 64); (51%nat, 2 ^ 31)] v r
          [ir_ret r mod 2 ^ 64; NI - IPAD; ic_total_in c; ic_total_out c; is_total s; is_check s; ir_out r - ir_left r] NoVals F0
          stL R1 HR1 Hfr2 Hms2 end.
        5: l1sx_ob_sok. 4: l1sx_ob_fb. 3: l1sx_ob_vb. 2: l1sx_ob_pins. 1: l1sx_ob_sc.
      all: try arm_side.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTT1b7" G end.
      t1_join Hmslg Hfrlg Hms2 Hfr2 Hms1 Hfr1. t1_ms Hms1 Hout HinB.
      exists R1. split; [unfold MT1; by_run Hms1|]. split; [exact HM9|].
      t1_regs HR1 Hfr1 P8 P9 P18 P25 P23 P3 P4.
      split; [intros X; discriminate X|].
      intros _. split; [symex_reg HR1 (10%bv : reg) as Q; exact Q|].
      split; [symex_reg HR1 (11%bv : reg) as Q; rewrite Q; rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); rewrite ?szwrap32_small by (clear - Hout; lia); rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); f_equal; lia|].
      split; [symex_reg HR1 (12%bv : reg) as Q; rewrite Q; rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); rewrite ?szwrap32_small by (clear - Hout; lia); rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); first [reflexivity | f_equal; lia]|].
      split; [symex_reg HR1 (1%bv : reg) as Q; exact Q|].
      symex_reg HR1 (22%bv : reg) as Q; exact Q.
    }
    replace (noupd s r) with (ir_out r - ir_left r =? 0) by (unfold noupd; rewrite Hw; destruct (ir_out r - ir_left r =? 0); reflexivity).
    pose proof (code_read_op DPImg.psegs M (cv_S v + 16) 5 C16) as R16. rewrite code_op_eq in R16. change (5 mod 256) with 5 in R16.
    destruct (Z.eqb_spec (ir_out r - ir_left r) 0) as [E0|E0].
    - (* wrap 5, out = left: no check update *)
      assert (Eol : ir_out r = ir_left r) by (clear - E0; lia).
      (* LEG 2 (          run split): the tail from +0x1bd4, wrap 5 *)
      lazymatch type of Hmslg with msteps _ _ ?stL =>
        l1sx_armP lv_pins ilL 40%nat [false; true]
          (@nil (option expr))
          [(21, EVar 46%nat); (25, EVar 42%nat); (20, EVar 50%nat); (12, EVar 50%nat); (14, ELit 4)]
          [(45%nat, 2 ^ 64); (46%nat, 2 ^ 31); (47%nat, 2 ^ 64); (48%nat, 2 ^ 64); (49%nat, 2 ^ 64); (50%nat, 2 ^ 31)] v r
          [ir_ret r mod 2 ^ 64; NI - IPAD; ic_total_in c; ic_total_out c; is_total s; ir_out r - ir_left r] NoVals F0
          stL R1 HR1 Hfr2 Hms2 end.
        5: l1sx_ob_sok. 4: l1sx_ob_fb. 3: l1sx_ob_vb. 2: l1sx_ob_pins. 1: l1sx_ob_sc.
      all: try arm_side.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTT1a5" G end.
      t1_join Hmslg Hfrlg Hms2 Hfr2 Hms1 Hfr1. t1_ms Hms1 Hout HinB.
      exists R1. split; [unfold MT1; by_run Hms1|]. split; [exact HM9|].
      t1_regs HR1 Hfr1 P8 P9 P18 P25 P23 P3 P4.
      split; [intros _; split; [rewrite (Hfr1 (10%bv : reg) eq_refl); exact P10 | split; [rewrite (Hfr1 (11%bv : reg) eq_refl); exact P11 | rewrite (Hfr1 (1%bv : reg) eq_refl); exact P1]]|].
      intros X; discriminate X.
    - (* wrap 5, out <> left: flags = 0, adler32 *)
      destruct (Hf Hw) as [Hf0|Hf0]; [| exfalso; clear - E0 Hf0; lia].
      rewrite Hf0 in C24. rewrite Hf0.
      (* LEG 2 (          run split): the tail from +0x1bd4, wrap 5 *)
      lazymatch type of Hmslg with msteps _ _ ?stL =>
        l1sx_armP lv_pins ilL 50%nat [false; false; true]
          [RVal (ELit 0); RVal (EVar 50%nat)]
          [(21, EVar 46%nat); (25, EVar 42%nat); (20, EVar 51%nat); (12, EVar 51%nat); (14, ELit 4)]
          [(45%nat, 2 ^ 64); (46%nat, 2 ^ 31); (47%nat, 2 ^ 64); (48%nat, 2 ^ 64); (49%nat, 2 ^ 64); (50%nat, 2 ^ 64); (51%nat, 2 ^ 31)] v r
          [ir_ret r mod 2 ^ 64; NI - IPAD; ic_total_in c; ic_total_out c; is_total s; is_check s; ir_out r - ir_left r] NoVals F0
          stL R1 HR1 Hfr2 Hms2 end.
        5: l1sx_ob_sok. 4: l1sx_ob_fb. 3: l1sx_ob_vb. 2: l1sx_ob_pins. 1: l1sx_ob_sc.
      all: try arm_side.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTT1b5" G end.
      t1_join Hmslg Hfrlg Hms2 Hfr2 Hms1 Hfr1. t1_ms Hms1 Hout HinB.
      exists R1. split; [unfold MT1; by_run Hms1|]. split; [exact HM9|].
      t1_regs HR1 Hfr1 P8 P9 P18 P25 P23 P3 P4.
      split; [intros X; discriminate X|].
      intros _. split; [symex_reg HR1 (10%bv : reg) as Q; exact Q|].
      split; [symex_reg HR1 (11%bv : reg) as Q; rewrite Q; rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); rewrite ?szwrap32_small by (clear - Hout; lia); rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); f_equal; lia|].
      split; [symex_reg HR1 (12%bv : reg) as Q; rewrite Q; rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); rewrite ?szwrap32_small by (clear - Hout; lia); rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); first [reflexivity | f_equal; lia]|].
      split; [symex_reg HR1 (1%bv : reg) as Q; exact Q|].
      symex_reg HR1 (22%bv : reg) as Q; exact Q.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma lv_T2 : forall s c r R M A,
    LMEM v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v -> 0 <= A < 2 ^ 64 -> is_bits s = ir_bits r -> 0 <= ir_bits r < 64 -> 0 <= ir_left r < 2 ^ 31 ->
    getr R 2 = zw (cv_sp v - 224) -> getr R 8 = zw (cv_S v) -> getr R 10 = zw A -> getr R 22 = zw (ir_left r) ->
    let M' := wbytes (wbytes M (zw (cv_S v + 40)) (Z_to_le_bytes 8 A)) (zw (cv_ZP v + 96)) (Z_to_le_bytes 8 A) in
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1c00))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1c1c))) M' s6p_rom)
      /\ LMEM v (mkW (iset_check s A) (icset_adler c A) r) M'
      /\ getr R1 10 = zw (cv_ZP v) /\ getr R1 11 = zw (cv_flush v) /\ getr R1 1 = zw (ir_left r) /\ getr R1 24 = zw (ir_bits r)
      /\ (forall rg : reg, reg_in rg [1; 10; 11; 24]%bv = false -> getr R1 rg = getr R rg).
  Proof.
    intros s c r R M A HM Hput HA Hbits Bbits Bleft G2 G25 G10 G21. cbv zeta.
    open_ictx C. pose proof HM as HM0. open_lmem HM. open_frame Mfr. unfold mapped in *.
    pose proof (is6p_bits_h _ _ _ _ Msc) as C88. rewrite Hbits in C88.
    symex DPImg.psegs ilL 16%nat (@nil bool) [RVal (EVar 37%nat); RVal (EVar 34%nat); RVal (EVar 35%nat)]
      [(2, EVar 32%nat); (8, EVar 33%nat); (10, EVar 36%nat); (22, EVar 38%nat)]
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 7); (36%nat, 2 ^ 64); (37%nat, 64); (38%nat, 2 ^ 31)] NoRegions
      [cv_sp v - 224; cv_S v; cv_ZP v; cv_flush v; A; ir_bits r; ir_left r] NoVals F0 F0'
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1c00))) M s6p_rom) R1 HR1 Hfr1 Hms1.
    all: try arm_side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTT2" G end.
    exists R1. split; [by_run Hms1|].
    split.
    { apply (LMEM_store_adler v C (iset_check s A) c r _ A); [| exact Hput].
      apply (LMEM_store_scalar v C s c r _ M 40 _ HM0); [lia | cbn; lia | exact Hput | | destruct s; reflexivity | destruct s; reflexivity | destruct s; reflexivity | destruct s; reflexivity].
      apply (is6p_upd_check_h M (cv_S v) _ s A Msc); [clear - CS; lia | unfold is6_SIZE; clear - CS; lia]. }
    split; [symex_reg HR1 (10%bv : reg) as Q10; exact Q10|]. split; [symex_reg HR1 (11%bv : reg) as Q11; exact Q11|].
    split; [symex_reg HR1 (1%bv : reg) as Q1; exact Q1|]. split; [symex_reg HR1 (24%bv : reg) as Q23; rewrite Q23; rewrite ?szwrap32_small by (clear - Bbits; lia); reflexivity|].
    fr_weak Hfr1.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Definition needv (s : inflate_state) (r : iregs) : bool :=
    negb (is_wsize s =? 0) || (negb (ir_out r - ir_left r =? 0) && (is_mode s <? BAD) && ((is_mode s <? CHECK) || negb (cv_flush v =? Z_FINISH))).

  Lemma needv_leave_need : forall s c r,
    ic_avail_out c = ir_left r -> leave_need (cv_flush v) s c r = needv s r.
  Proof.
    intros s c r Hao. unfold leave_need, needv. rewrite Hao.
    replace (ir_out r =? ir_left r) with (ir_out r - ir_left r =? 0); [reflexivity|].
    destruct (Z.eqb_spec (ir_out r) (ir_left r)); destruct (Z.eqb_spec (ir_out r - ir_left r) 0); try reflexivity; lia.
  Qed.

  Definition t3_pins : list (Z * expr) :=
    [(2, EVar 32%nat); (8, EVar 33%nat); (10, EVar 34%nat); (11, EVar 35%nat);
     (1, EVar 39%nat); (19, EAdd (EVar 37%nat) (EVar 38%nat)); (24, EVar 45%nat);
     (20, ESub (EVar 42%nat) (EVar 39%nat)); (25, EVar 42%nat)].
  Definition t3_vb : list (nat * Z) := [(45%nat, 64); (46%nat, 16211); (47%nat, 2 ^ 32); (48%nat, 8388609)].

  Lemma lv_T3 : forall s c r R M,
    LMEM v (mkW s c r) M -> RINV NI NO r -> ic_next_out c = ir_put r ->
    0 <= is_bits s < 64 -> - 2 ^ 31 <= is_last s < 2 ^ 31 -> HEAD <= is_mode s <= MEM -> (is_wsize s = 0 \/ is_wsize s = cv_WN v) ->
    getr R 2 = zw (cv_sp v - 224) -> getr R 8 = zw (cv_S v) -> getr R 10 = zw (cv_ZP v) -> getr R 11 = zw (cv_flush v) ->
    getr R 1 = zw (ir_left r) -> getr R 24 = zw (is_bits s) -> getr R 19 = zw (cv_P0 v + ir_put r) ->
    getr R 20 = zw (ir_out r - ir_left r) -> getr R 25 = zw (ir_out r) ->
    exists R1 bs,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1c1c))) M s6p_rom)
                     (mkst R1 (Z_to_bv 64 (if needv s r then pc6p_uw else (addr! (AddrP.f_inflate + 0x1ccc)))) (wbytes M (zw (cv_ZP v + 88)) bs) s6p_rom)
      /\ length bs = 4%nat /\ bs = Z_to_le_bytes 4 (dtv s)
      /\ getr R1 2 = zw (cv_sp v - 224)
      /\ (forall rg : reg, reg_in rg [1; 5; 6; 11; 12; 13; 14; 15; 16; 17; 19]%bv = false -> getr R1 rg = getr R rg)
      /\ (needv s r = true -> getr R1 10 = zw (cv_ZP v) /\ getr R1 11 = zw (cv_P0 v + ir_put r) /\ getr R1 12 = zw (ir_out r - ir_left r)
                           /\ getr R1 1 = zw pc6p_uw_ret /\ getr R1 19 = zw (ir_left r))
      /\ (needv s r = false -> getr R1 11 = zw (cv_flush v) /\ getr R1 1 = zw (ir_left r) /\ getr R1 19 = zw (cv_P0 v + ir_put r)).
  Proof.
    intros s c r R M HM RI Hno Hbits Hlast Hmode Hws G2 G25 G10 G11 G1 G23 G18 G19 G24.
    open_ictx C. open_lmem HM. open_zs Mzs. open_rinv RI. unfold mapped in *. unfold HEAD, MEM in Hmode.
    pose proof (is6p_mode_h _ _ _ _ Msc) as C8. pose proof (is6p_last_h _ _ _ _ Msc) as C12. pose proof (is6p_wsize_h _ _ _ _ Msc) as C60.
    rewrite Hno in Z24.
    assert (Hla : - 2 ^ 31 <= is_last s < 2 ^ 31) by exact Hlast.
    assert (Hmo : 0 <= is_mode s) by (clear - Hmode; lia).
    assert (Blast : 0 <= is_last s mod 2 ^ 32 < 2 ^ 32) by (apply Z.mod_pos_bound; lia).
    assert (Hws' : 0 <= is_wsize s < 8388609) by (clear - Hws CWB; lia).
    assert (Hout : 0 <= ir_out r - ir_left r <= ir_put r /\ ir_out r - ir_left r < 2 ^ 31) by (clear - Rout Routp Rpt0 Rpl Rlf0 CP0; lia).
    assert (G19' : getr R 20 = zw (ir_out r - ir_left r)) by exact G19.
    unfold needv, BAD, CHECK, Z_FINISH.
    Local Ltac t3_post R1 HR1 Hfr1 Hms1 s Hla Hmo G2 :=
      rewrite (dtv_exec (is_bits s) (is_last s) (is_mode s) Hla Hmo) in Hms1;
      eexists R1, _; split; [by_run Hms1|]; split; [reflexivity|]; split; [reflexivity|];
      split; [rewrite (Hfr1 (2%bv : reg) eq_refl); exact G2|];
      split; [fr_weak Hfr1|];
      split;
      [ let Hnd := fresh "Hnd" in intros Hnd;
        first [ discriminate Hnd
              | let Q10 := fresh "Q10" in let Q11 := fresh "Q11" in let Q12 := fresh "Q12" in let Q1 := fresh "Q1" in let Q18 := fresh "Q18" in
                split; [symex_reg HR1 (10%bv : reg) as Q10; exact Q10|];
                split; [symex_reg HR1 (11%bv : reg) as Q11; exact Q11|];
                split; [symex_reg HR1 (12%bv : reg) as Q12; rewrite Q12; rewrite ?szwrap32_small by lia; first [reflexivity | f_equal; lia]|];
                split; [symex_reg HR1 (1%bv : reg) as Q1; exact Q1 | symex_reg HR1 (19%bv : reg) as Q18; exact Q18]
              | match goal with |- ?G => idtac "T3POSTT LEFT" G end ]
      | let Hnd := fresh "Hnd" in intros Hnd;
        first [ discriminate Hnd
              | split; [rewrite (Hfr1 (11%bv : reg) eq_refl); assumption | split; [rewrite (Hfr1 (1%bv : reg) eq_refl); assumption | rewrite (Hfr1 (19%bv : reg) eq_refl); assumption]]
              | match goal with |- ?G => idtac "T3POSTF LEFT" G end ] ].
    (*     (         ,      run split): the 6 walks below all start with the straight-line prefix inflate+0x1c1c ..
       +0x1c74 (3 loads, 1 store; 3.25 of each 3.2-3.7 s u walk,       round p7): LEG 1 once here; each case walks only
       its tail (LEG 2); t1_join (from lv_T1) joins the runs for the unchanged t3_post *)
    l1sx_armP t3_pins (ilSx [(addr! (AddrP.f_inflate + 0x1c74))] []) 30%nat (@nil bool)
      [RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 48%nat)]
      (@nil (Z * expr)) t3_vb v r [is_bits s; is_mode s; is_last s mod 2 ^ 32; is_wsize s] NoVals F0
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1c1c))) M s6p_rom) R3l HR3l Hfr3l Hms3l.
    5: l1sx_ob_sok. 4: l1sx_ob_fb. 3: l1sx_ob_vb. 2: l1sx_ob_pins. 1: l1sx_ob_sc.
    all: try arm_side.
    symex_reg HR3l (12%bv : reg) as Q3l12. symex_reg HR3l (15%bv : reg) as Q3l15.
    assert (B3l2 : getr R3l 2 = zw (cv_sp v - 224)) by (rewrite (Hfr3l (2%bv : reg) eq_refl); exact G2).
    assert (B3l8 : getr R3l 8 = zw (cv_S v)) by (rewrite (Hfr3l (8%bv : reg) eq_refl); exact G25).
    assert (B3l10 : getr R3l 10 = zw (cv_ZP v)) by (rewrite (Hfr3l (10%bv : reg) eq_refl); exact G10).
    assert (B3l11 : getr R3l 11 = zw (cv_flush v)) by (rewrite (Hfr3l (11%bv : reg) eq_refl); exact G11).
    assert (B3l1 : getr R3l 1 = zw (ir_left r)) by (rewrite (Hfr3l (1%bv : reg) eq_refl); exact G1).
    assert (B3l24 : getr R3l 24 = zw (is_bits s)) by (rewrite (Hfr3l (24%bv : reg) eq_refl); exact G23).
    assert (B3l19 : getr R3l 19 = zw (cv_P0 v + ir_put r)) by (rewrite (Hfr3l (19%bv : reg) eq_refl); exact G18).
    assert (B3l20 : getr R3l 20 = zw (ir_out r - ir_left r)) by (rewrite (Hfr3l (20%bv : reg) eq_refl); exact G19).
    assert (B3l25 : getr R3l 25 = zw (ir_out r)) by (rewrite (Hfr3l (25%bv : reg) eq_refl); exact G24).
    lazymatch type of Hms3l with msteps _ _ (mkst _ _ ?ML _) =>
      lazymatch type of Z24 with cell ?sg _ ?a ?w ?vv =>
        assert (Z24L : cell sg ML a w vv)
          by (repeat (apply cell_write_other;
                      [ | lia | cbn; lia | lia | cbn; lia | cbn; first [ (clear - CZP; lia) | (clear - CZS; unfold sep in CZS; lia) | sep_solve ] ]);
              exact Z24) end end.
    destruct (Z.eqb_spec (is_wsize s) 0) as [W0|W1]; cbn [negb orb].
    - destruct (Z.eqb_spec (ir_out r - ir_left r) 0) as [O0|O1]; cbn [negb andb].
      + lazymatch type of Hms3l with msteps _ _ ?stL =>   (* LEG 2 (          run split) *)
          l1sx_armP t3_pins ilL 40%nat [true; true] (@nil (option expr))
            [(12, EVar 46%nat); (15, EVar 48%nat)] t3_vb v r [is_bits s; is_mode s; is_last s mod 2 ^ 32; is_wsize s] NoVals F0
            stL R1 HR1 Hfr2 Hms2 end.
          5: l1sx_ob_sok. 4: l1sx_ob_fb. 3: l1sx_ob_vb. 2: l1sx_ob_pins. 1: l1sx_ob_sc.
        all: try arm_side.
        all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "LEFT3B" G end.
        t1_join Hms3l Hfr3l Hms2 Hfr2 Hms1 Hfr1.
        t3_post R1 HR1 Hfr1 Hms1 s Hla Hmo G2.
      + destruct (Z.ltb_spec (is_mode s) 16209) as [B0|B1]; cbn [andb].
        * destruct (Z.eqb_spec (cv_flush v) 4) as [F4|F4]; cbn [negb orb].
          -- destruct (Z.ltb_spec (is_mode s) 16206) as [K0|K1].
             ++ lazymatch type of Hms3l with msteps _ _ ?stL =>   (* LEG 2 (          run split) *)
                  l1sx_armP t3_pins ilL 40%nat [true; false; false; false; true] [RVal (EAdd (EVar 37%nat) (EVar 38%nat))]
                    [(12, EVar 46%nat); (15, EVar 48%nat)] t3_vb v r [is_bits s; is_mode s; is_last s mod 2 ^ 32; is_wsize s] NoVals F0
                    stL R1 HR1 Hfr2 Hms2 end.
                  5: l1sx_ob_sok. 4: l1sx_ob_fb. 3: l1sx_ob_vb. 2: l1sx_ob_pins. 1: l1sx_ob_sc.
                all: try arm_side.
                all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "LEFT3E" G end.
                t1_join Hms3l Hfr3l Hms2 Hfr2 Hms1 Hfr1.
                t3_post R1 HR1 Hfr1 Hms1 s Hla Hmo G2.
             ++ lazymatch type of Hms3l with msteps _ _ ?stL =>   (* LEG 2 (          run split) *)
                  l1sx_armP t3_pins ilL 40%nat [true; false; false; false; false] (@nil (option expr))
                    [(12, EVar 46%nat); (15, EVar 48%nat)] t3_vb v r [is_bits s; is_mode s; is_last s mod 2 ^ 32; is_wsize s] NoVals F0
                    stL R1 HR1 Hfr2 Hms2 end.
                  5: l1sx_ob_sok. 4: l1sx_ob_fb. 3: l1sx_ob_vb. 2: l1sx_ob_pins. 1: l1sx_ob_sc.
                all: try arm_side.
                all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "LEFT3F" G end.
                t1_join Hms3l Hfr3l Hms2 Hfr2 Hms1 Hfr1.
                t3_post R1 HR1 Hfr1 Hms1 s Hla Hmo G2.
          -- lazymatch type of Hms3l with msteps _ _ ?stL =>   (* LEG 2 (          run split) *)
               l1sx_armP t3_pins ilL 40%nat [true; false; false; true] [RVal (EAdd (EVar 37%nat) (EVar 38%nat))]
                 [(12, EVar 46%nat); (15, EVar 48%nat)] t3_vb v r [is_bits s; is_mode s; is_last s mod 2 ^ 32; is_wsize s] NoVals F0
                 stL R1 HR1 Hfr2 Hms2 end.
               5: l1sx_ob_sok. 4: l1sx_ob_fb. 3: l1sx_ob_vb. 2: l1sx_ob_pins. 1: l1sx_ob_sc.
             all: try arm_side.
             all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "LEFT3D" G end.
             replace ((is_mode s <? 16206) || true) with true by (destruct (is_mode s <? 16206); reflexivity).
             t1_join Hms3l Hfr3l Hms2 Hfr2 Hms1 Hfr1.
             t3_post R1 HR1 Hfr1 Hms1 s Hla Hmo G2.
        * lazymatch type of Hms3l with msteps _ _ ?stL =>   (* LEG 2 (          run split) *)
            l1sx_armP t3_pins ilL 40%nat [true; false; true] (@nil (option expr))
              [(12, EVar 46%nat); (15, EVar 48%nat)] t3_vb v r [is_bits s; is_mode s; is_last s mod 2 ^ 32; is_wsize s] NoVals F0
              stL R1 HR1 Hfr2 Hms2 end.
            5: l1sx_ob_sok. 4: l1sx_ob_fb. 3: l1sx_ob_vb. 2: l1sx_ob_pins. 1: l1sx_ob_sc.
          all: try arm_side.
          all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "LEFT3C" G end.
          t1_join Hms3l Hfr3l Hms2 Hfr2 Hms1 Hfr1.
          t3_post R1 HR1 Hfr1 Hms1 s Hla Hmo G2.
    - lazymatch type of Hms3l with msteps _ _ ?stL =>   (* LEG 2 (          run split) *)
        l1sx_armP t3_pins ilL 40%nat [false] [RVal (EAdd (EVar 37%nat) (EVar 38%nat))]
          [(12, EVar 46%nat); (15, EVar 48%nat)] t3_vb v r [is_bits s; is_mode s; is_last s mod 2 ^ 32; is_wsize s] NoVals F0
          stL R1 HR1 Hfr2 Hms2 end.
        5: l1sx_ob_sok. 4: l1sx_ob_fb. 3: l1sx_ob_vb. 2: l1sx_ob_pins. 1: l1sx_ob_sc.
      all: try arm_side.
      all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "LEFT3A" G end.
      t1_join Hms3l Hfr3l Hms2 Hfr2 Hms1 Hfr1.
      t3_post R1 HR1 Hfr1 Hms1 s Hla Hmo G2.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma lv_ret : forall r R M,
    RINV NI NO r -> - 2 ^ 31 <= ir_ret r < 2 ^ 31 ->
    getr R 2 = zw (cv_sp v - 224) -> getr R 11 = zw (cv_flush v) ->
    getr R 21 = zw (NI - IPAD) -> getr R 18 = zw (ir_have r) -> getr R 25 = zw (ir_out r) -> getr R 1 = zw (ir_left r) ->
    getr R 9 = zw (ir_ret r) ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1ccc))) M s6p_rom) (mkst R1 (Z_to_bv 64 pc6p_ret) M s6p_rom)
      /\ getr R1 21 = zw (retv (cv_flush v) r) /\ getr R1 2 = zw (cv_sp v - 224)
      /\ (forall rg : reg, reg_in rg [9; 10; 11; 12; 21]%bv = false -> getr R1 rg = getr R rg).
  Proof.
    intros r R M RI Hret G2 G11 G20 G9 G24 G1 G8.
    open_ictx C. open_rinv RI.
    assert (G8' : getr R 9 = zw (ir_ret r mod 2 ^ 64)) by (rewrite zw_mod; exact G8).
    assert (Hrm : 0 <= ir_ret r mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
    destruct ((((NI - IPAD - ir_have r =? 0) && (ir_out r - ir_left r =? 0)) || (cv_flush v =? Z_FINISH)) && (ir_ret r =? Z_OK)) eqn:ER;
      unfold Z_FINISH, Z_OK in ER;
      [ pose proof (proj2 (sel01 ((cv_flush v + -4) mod 2 ^ 64 <? 1) (Z.lor (Z.lxor (NI - IPAD) (ir_have r)) (Z.lxor (ir_out r) (ir_left r)) <? 1) (ir_ret r mod 2 ^ 64 <? 1))
                      ltac:(rewrite sel_flush4, sel_ret0, sel_inout by (clear - Cflush Hret Rhv0 Rnh Rnx0 Rlf0 Rout CI0; lia); exact ER)) as BR
      | pose proof (sel01f ((cv_flush v + -4) mod 2 ^ 64 <? 1) (Z.lor (Z.lxor (NI - IPAD) (ir_have r)) (Z.lxor (ir_out r) (ir_left r)) <? 1) (ir_ret r mod 2 ^ 64 <? 1)
                      ltac:(rewrite sel_flush4, sel_ret0, sel_inout by (clear - Cflush Hret Rhv0 Rnh Rnx0 Rlf0 Rout CI0; lia); exact ER)) as BR ].
    - symex DPImg.psegs ilL 30%nat [false] (@nil (option expr))
        [(2, EVar 32%nat); (11, EVar 35%nat); (21, EVar 45%nat); (18, EVar 36%nat); (25, EVar 42%nat); (1, EVar 39%nat); (9, EVar 46%nat)]
        [(32%nat, 2 ^ 63); (35%nat, 7); (36%nat, 2 ^ 31); (39%nat, 2 ^ 31); (42%nat, 2 ^ 31); (45%nat, 2 ^ 31); (46%nat, 2 ^ 64)] NoRegions
        [cv_sp v - 224; 0; 0; cv_flush v; ir_have r; 0; 0; ir_left r; 0; 0; ir_out r; 0; 0; NI - IPAD; ir_ret r mod 2 ^ 64] NoVals F0 F0'
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1ccc))) M s6p_rom) R1 HR1 Hfr1 Hms1.
      all: try arm_side.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTRETa" G end.
      exists R1. split; [by_run Hms1|].
      split; [symex_reg HR1 (21%bv : reg) as Q; rewrite Q; unfold retv, Z_FINISH, Z_OK, Z_BUF_ERROR; rewrite (wrap32_eqb0 (NI - IPAD - ir_have r)) by (clear - Rnx0 Rhv0 Rnh CI0; lia); rewrite ER; first [reflexivity | apply zw_mod]|].
      split; [rewrite (Hfr1 (2%bv : reg) eq_refl); exact G2 | fr_weak Hfr1].
    - symex DPImg.psegs ilL 30%nat [true] (@nil (option expr))
        [(2, EVar 32%nat); (11, EVar 35%nat); (21, EVar 45%nat); (18, EVar 36%nat); (25, EVar 42%nat); (1, EVar 39%nat); (9, EVar 46%nat)]
        [(32%nat, 2 ^ 63); (35%nat, 7); (36%nat, 2 ^ 31); (39%nat, 2 ^ 31); (42%nat, 2 ^ 31); (45%nat, 2 ^ 31); (46%nat, 2 ^ 64)] NoRegions
        [cv_sp v - 224; 0; 0; cv_flush v; ir_have r; 0; 0; ir_left r; 0; 0; ir_out r; 0; 0; NI - IPAD; ir_ret r mod 2 ^ 64] NoVals F0 F0'
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1ccc))) M s6p_rom) R1 HR1 Hfr1 Hms1.
      all: try arm_side.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTRETb" G end.
      exists R1. split; [by_run Hms1|].
      split; [symex_reg HR1 (21%bv : reg) as Q; rewrite Q; unfold retv, Z_FINISH, Z_OK, Z_BUF_ERROR; rewrite (wrap32_eqb0 (NI - IPAD - ir_have r)) by (clear - Rnx0 Rhv0 Rnh CI0; lia); rewrite ER; first [reflexivity | apply zw_mod]|].
      split; [rewrite (Hfr1 (2%bv : reg) eq_refl); exact G2 | fr_weak Hfr1].
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma lv_R0 : forall (left : Z) R M,
    iframe6p v M -> 0 <= left < 2 ^ 31 ->
    getr R 2 = zw (cv_sp v - 224) -> getr R 10 = zw 0 -> getr R 19 = zw left ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 pc6p_uw_ret) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1ccc))) M s6p_rom)
      /\ getr R1 1 = zw left /\ getr R1 11 = zw (cv_flush v)
      /\ (forall rg : reg, reg_in rg [1; 11]%bv = false -> getr R1 rg = getr R rg).
  Proof.
    intros left R M HF Hleft G2 G10 G18.
    open_ictx C. pose proof HF as Mfr. open_frame Mfr.
    symex DPImg.psegs ilL 8%nat [true] [RVal (EVar 35%nat)]
      [(2, EVar 32%nat); (10, ELit 0); (19, EVar 39%nat)]
      [(32%nat, 2 ^ 63); (35%nat, 7); (39%nat, 2 ^ 31)] NoRegions
      [cv_sp v - 224; 0; 0; cv_flush v; 0; 0; 0; left] NoVals F0 F0'
      (mkst R (Z_to_bv 64 pc6p_uw_ret) M s6p_rom) R1 HR1 Hfr1 Hms1.
    all: try arm_side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTR0" G end.
    exists R1. split; [by_run Hms1|].
    split; [symex_reg HR1 (1%bv : reg) as Q1; exact Q1|]. split; [symex_reg HR1 (11%bv : reg) as Q11; exact Q11|].
    fr_weak Hfr1.
  Qed.

  (* [comment removed for export] *)
(* [comment removed for export] *)
End Leave.
End FXG.
